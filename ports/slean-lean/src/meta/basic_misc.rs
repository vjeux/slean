//! Port of part of Lean v4.37.0's `src/Lean/Meta/Basic.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: small `MetaM` operations (the zeta-delta set, local
//! declarations by user name, `instantiateForall`/`instantiateLambda`, `mkFunUnit`, the
//! inductive-predicate tests, `sortFVarIds`, `getParamNames`, `getConfigWithKey`, `isDefEq`).

#![forbid(unsafe_code)]

use crate::m;
use crate::meta::basic::{MetaM, MetaOps as _};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat};
use lean_types::init::prelude::Name;
use lean_types::lean::core_m::RecordedDepsApi as _;
use lean_types::lean::core_m::StateApi as _;
use lean_types::lean::declaration::{ConstantInfoView, InductiveVal, InductiveValApi as _};
use lean_types::lean::expr::{Expr, ExprView, FVarId};
use lean_types::lean::local_context::LocalDecl;
use lean_types::lean::meta::basic::{
    ConfigWithKey, ConfigWithKeyApi as _, ContextApi as _, State, StateApi as _,
};
use lean_types::lean_std::data::tree_set::basic::TreeSet;
use lean_types::prelude::*;
use slean_rt::containers::TreeSetExt as _;

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(a.name(), b.name())
}

/// `getZetaDeltaFVarIds`.
pub fn get_zeta_delta_fvar_ids(m: &MetaM<'_>) -> TreeSet<FVarId> {
    m.with_state(|s: &State| s.zeta_delta_f_var_ids().clone())
}

/// `addZetaDeltaFVarId fvarId`.
pub fn add_zeta_delta_fvar_id(m: &mut MetaM<'_>, fvar_id: FVarId) {
    m.state().update(|s: State| {
        let set = s.zeta_delta_f_var_ids().clone().insert(fvar_cmp, fvar_id);
        s.with_zeta_delta_f_var_ids(set)
    });
}

/// `getLocalDeclFromUserName userName`.
pub fn get_local_decl_from_user_name(m: &mut MetaM<'_>, user_name: &Name) -> MetaResult<LocalDecl> {
    let lctx = m.ctx().lctx().clone();
    match crate::data::vocab::local_context::find_from_user_name_q(&lctx, user_name)
        .get()
        .cloned()
    {
        Some(d) => Ok(d),
        None => crate::meta::imports::throw_error_meta(
            m,
            m!("unknown local declaration `", user_name.clone(), "`"),
        ),
    }
}

/// `getFVarFromUserName userName`.
pub fn get_fvar_from_user_name(m: &mut MetaM<'_>, user_name: &Name) -> MetaResult<Expr> {
    let d = get_local_decl_from_user_name(m, user_name)?;
    Ok(Expr::fvar(crate::data::vocab::local_context::fvar_id(&d)))
}

/// `instantiateForallAux ps i e`.
pub fn instantiate_forall_aux(
    m: &mut MetaM<'_>,
    ps: &[Expr],
    i: usize,
    e: Expr,
) -> MetaResult<Expr> {
    let mut e = e;
    for p in &ps[i.min(ps.len())..] {
        let w = m.whnf(e)?;
        match w.view() {
            ExprView::ForallE { body, .. } => e = slean_leanobj::instantiate::instantiate1(body, p),
            _ => {
                return crate::meta::imports::throw_error_meta(
                    m,
                    m!("invalid instantiateForall, too many parameters"),
                );
            }
        }
    }
    Ok(e)
}

/// `instantiateLambdaAux ps i e`.
pub fn instantiate_lambda_aux(
    m: &mut MetaM<'_>,
    ps: &[Expr],
    i: usize,
    e: Expr,
) -> MetaResult<Expr> {
    let mut e = e;
    for p in &ps[i.min(ps.len())..] {
        let w = m.whnf(e)?;
        match w.view() {
            ExprView::Lam { body, .. } => e = slean_leanobj::instantiate::instantiate1(body, p),
            _ => {
                return crate::meta::imports::throw_error_meta(
                    m,
                    m!("invalid instantiateLambda, too many parameters"),
                );
            }
        }
    }
    Ok(e)
}

/// `mkFunUnit a`: `fun (x : Unit) => a` with a fresh user name `x`.
pub fn mk_fun_unit(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
    let x = crate::env::core_m_ops::mk_fresh_user_name(
        m.core_mut(),
        Name::str(Name::anonymous(), LString::new("x")),
    )?;
    let unit = Expr::r#const(
        Name::str(Name::anonymous(), LString::new("Unit")),
        lean_types::List::nil(),
    );
    Ok(crate::data::vocab::expr::mk_lambda(
        x,
        lean_types::lean::expr::BinderInfo::Default,
        unit,
        a,
    ))
}

/// `isInductivePredicateVal indVal`: the type's codomain, in default transparency, is `Prop`.
pub fn is_inductive_predicate_val(m: &mut MetaM<'_>, ind_val: &InductiveVal) -> MetaResult<bool> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let ty = ind_val.to_constant_val().r#type().clone();
    m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
        let w = m.whnf_d(ty)?;
        Ok(match w.view() {
            ExprView::Sort { u } => *u == lean_types::lean::level::Level::zero(),
            _ => false,
        })
    })
}

/// `isInductivePredicate? declName`.
pub fn is_inductive_predicate_q(
    m: &mut MetaM<'_>,
    decl_name: &Name,
) -> MetaResult<Option<InductiveVal>> {
    let env = m.env();
    match crate::env::environment::find_non_thm(&env, decl_name, false) {
        Some(c) => match c.view() {
            ConstantInfoView::InductInfo { val } => {
                let val = val.clone();
                Ok(if is_inductive_predicate_val(m, &val)? {
                    Some(val)
                } else {
                    None
                })
            }
            _ => Ok(None),
        },
        None => Ok(None),
    }
}

/// `sortFVarIds fvarIds`: by local declaration index; ids missing from the context first, those
/// by `Name.quickLt`.
pub fn sort_fvar_ids(m: &MetaM<'_>, fvar_ids: &LArray<FVarId>) -> Vec<FVarId> {
    let lctx = m.ctx().lctx().clone();
    let idx = |f: &FVarId| -> Option<Nat> {
        crate::meta::meta_basic::lctx_find(&lctx, f).map(crate::data::vocab::local_context::index)
    };
    let lt = |a: &FVarId, b: &FVarId| -> bool {
        match (idx(a), idx(b)) {
            (Some(i), Some(j)) => i < j,
            (Some(_), None) => false,
            (None, Some(_)) => true,
            (None, None) => {
                slean_rt::containers::name::quick_cmp(a.name(), b.name())
                    == std::cmp::Ordering::Less
            }
        }
    };
    // `Array.qsort` with a strict order on distinct ids: any sort gives the same array.
    let mut v: Vec<FVarId> = fvar_ids.iter().cloned().collect();
    v.sort_by(|a, b| {
        if lt(a, b) {
            std::cmp::Ordering::Less
        } else if lt(b, a) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    });
    v
}

/// `getParamNames declName`: the user names of the type's telescope (reducing).
pub fn get_param_names(m: &mut MetaM<'_>, decl_name: &Name) -> MetaResult<Vec<Name>> {
    use lean_types::lean::declaration::ConstantValApi as _;
    let c = match m
        .with_env_ref(|env| crate::env::environment::find_const_val_info(env, decl_name, false))
    {
        Some(c) => c,
        None => crate::meta::imports::throw_unknown_constant(m, decl_name.clone())?,
    };
    let ty = c.r#type().clone();
    let names: LArray<Name> = m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
        let mut out = Vec::new();
        for x in xs {
            let fvar_id = crate::data::vocab::expr::fvar_id_bang(x);
            let decl = crate::meta::meta_basic::exports::fvar_id_get_decl(m, fvar_id)?;
            out.push(crate::data::vocab::local_context::user_name(&decl));
        }
        Ok(LArray::from_vec(out))
    })?;
    Ok(names.iter().cloned().collect())
}

/// `getConfigWithKey`: the configuration, its key recomputed.
pub fn get_config_with_key(m: &MetaM<'_>) -> ConfigWithKey {
    let c = m.ctx().keyed_config().config().clone();
    let k = crate::meta::basic_state::config_to_key(&c);
    ConfigWithKey::mk(c, k)
}

// ---------------------------------------------------------------------------------------------
// Class tests and transparency-dependent constant lookups

use lean_types::lean::declaration::ConstantInfo;

fn transparency(m: &MetaM<'_>) -> lean_types::init::meta_types::TransparencyMode {
    use lean_types::lean::meta::basic::ConfigApi as _;
    m.ctx().keyed_config().config().transparency()
}

/// `getTheoremInfo info`: the theorem only at `all` transparency.
pub fn get_theorem_info(m: &MetaM<'_>, info: &ConstantInfo) -> Option<ConstantInfo> {
    (transparency(m) == lean_types::init::meta_types::TransparencyMode::All).then(|| info.clone())
}

/// `getDefInfoTemp info`: the definition at `all` or `default` transparency, or when reducible.
pub fn get_def_info_temp(m: &MetaM<'_>, info: &ConstantInfo) -> Option<ConstantInfo> {
    use lean_types::init::meta_types::TransparencyMode as T;
    match transparency(m) {
        T::All | T::Default => Some(info.clone()),
        _ => {
            let name = crate::data::vocab::declaration::ci_name(info);
            ((crate::env::reducibility_attrs::get_reducibility_status_core_ex(m.env(), name) as u8)
                == 0)
                .then(|| info.clone())
        }
    }
}

/// `getConstTemp? constName`: theorems are hidden, definitions by transparency.
pub fn get_const_temp_q(m: &mut MetaM<'_>, const_name: &Name) -> MetaResult<Option<ConstantInfo>> {
    match crate::env::environment::find_meta(&m.env(), const_name, false) {
        Some(c) => Ok(match c.view() {
            ConstantInfoView::ThmInfo { .. } => None,
            ConstantInfoView::DefnInfo { .. } => get_def_info_temp(m, &c),
            _ => Some(c.clone()),
        }),
        None => crate::meta::imports::throw_unknown_constant::<ConstantInfo>(m, const_name.clone())
            .map(Some),
    }
}

/// `isClassQuickConst? constName`.
pub fn is_class_quick_const_q(
    m: &mut MetaM<'_>,
    const_name: &Name,
) -> MetaResult<crate::meta::basic::LOption<Name>> {
    use crate::meta::basic::LOption;
    if m.with_env_ref(|env| crate::env::class::is_class_ref(env, const_name)) {
        return Ok(LOption::Some(const_name.clone()));
    }
    Ok(match get_const_temp_q(m, const_name)? {
        Some(c) if matches!(c.view(), ConstantInfoView::DefnInfo { .. }) => LOption::Undef,
        _ => LOption::None,
    })
}

fn to_lean_loption(
    o: crate::meta::basic::LOption<Name>,
) -> lean_types::lean::data::l_option::LOption<Name> {
    use lean_types::lean::data::l_option::{LOption as L, LOptionApi as _};
    match o {
        crate::meta::basic::LOption::None => L::none(),
        crate::meta::basic::LOption::Undef => L::undef(),
        crate::meta::basic::LOption::Some(n) => L::some(n),
    }
}

/// `throwIsDefEqStuck`: `throw <| Exception.internal isDefEqStuckExceptionId` (no extra data).
pub fn throw_is_def_eq_stuck<T>() -> MetaResult<T> {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let id = crate::lean_globals::lean::meta::basic::IS_DEF_EQ_STUCK_EXCEPTION_ID
        .get()
        .clone();
    Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())))
}

/// `throw <| .internal stringLitToCtorExceptionId` (see `Config.stringLitToCtor`).
pub fn throw_string_lit_to_ctor<T>() -> MetaResult<T> {
    use lean_types::lean::data::kv_map::{KVMap, KVMapApi as _};
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let id = crate::lean_globals::lean::meta::basic::STRING_LIT_TO_CTOR_EXCEPTION_ID
        .get()
        .clone();
    Err(Exception::internal(id, KVMap::mk(lean_types::List::nil())))
}

/// `FVarId.throwUnknown fvarId` (CoreM): "unknown free variable `x`", with CoreM's message
/// context.
pub fn fvar_id_throw_unknown<T>(
    c: &mut crate::core::rt::core_m::CoreM<'_>,
    id: &lean_types::lean::expr::FVarId,
) -> Result<T, lean_types::lean::exception::Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use crate::core::rt::trace::TraceM as _;
    use lean_types::lean::exception::{Exception, ExceptionApi as _};
    let msg = crate::m!(
        "unknown free variable `",
        crate::core::rt::message::of_expr(&Expr::fvar(id.clone())),
        "`"
    );
    let r = c.ref_();
    let msg = c.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `e.replaceFVarsM fvars vs`: `(← e.abstractM fvars).instantiateRev vs`.
pub fn replace_fvars_m(
    m: &mut MetaM<'_>,
    e: Expr,
    fvars: &lean_obj::LArray<Expr>,
    vs: &lean_obj::LArray<Expr>,
) -> MetaResult<Expr> {
    let a = crate::meta::binding::exports::abstract_m(m, e, fvars)?;
    Ok(slean_leanobj::instantiate::instantiate_rev(&a, vs))
}

/// `getPPContext`: the environment, the metavariable and local contexts, Core's unrestricted
/// options, the current namespace and the open declarations.
pub fn get_pp_context(m: &mut MetaM<'_>) -> lean_types::lean::data::pp_context::PPContext {
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    use lean_types::lean::data::pp_context::{PPContext, PPContextApi as _};
    let cold = m.inner().ctx().to_cold().clone();
    PPContext::mk(
        m.env(),
        m.mctx().clone(),
        m.lctx().clone(),
        cold.options().clone(),
        cold.curr_namespace().clone(),
        cold.open_decls().clone(),
    )
}

/// `ppExprWithInfos e` in `MetaM`: `Lean.ppExprWithInfos` under `getPPContext`.
pub fn pp_expr_with_infos(
    m: &mut MetaM<'_>,
    e: Expr,
) -> lean_types::lean::util::pp_ext::FormatWithInfos {
    let ctx = get_pp_context(m);
    crate::env::pp_ext::pp_expr_with_infos(ctx, e)
}

/// `ppExpr e` in `MetaM`: the format of `ppExprWithInfos e`.
pub fn pp_expr(m: &mut MetaM<'_>, e: Expr) -> lean_types::init::data::format::basic::Format {
    use lean_types::lean::util::pp_ext::FormatWithInfosApi as _;
    pp_expr_with_infos(m, e).fmt_().clone()
}

/// `setInlineAttribute declName kind`: `Compiler.setInlineAttribute`'s environment, or its error.
pub fn set_inline_attribute(m: &mut MetaM<'_>, decl_name: Name, kind: u8) -> MetaResult<()> {
    use lean_types::init::prelude::ExceptView;
    let env = m.env();
    let r = crate::compiler_ir::compiler::inline_attrs::set_inline_attribute(
        env,
        decl_name,
        lean_types::lean::compiler::inline_attrs::InlineAttributeKind::from_repr(kind),
    );
    match r.view() {
        ExceptView::Ok { a0 } => {
            let env = a0.clone();
            crate::meta::imports::meta_modify_env(m, move |_| env);
            Ok(())
        }
        ExceptView::Error { a0 } => {
            let msg = crate::data::vocab::message_format::string_to_message_data_port(a0.clone());
            crate::meta::imports::throw_error_meta(m, msg)
        }
        _ => unreachable!(),
    }
}

/// `etaExpand e`: `fun xs => e xs` over the telescope of `e`'s type, at default transparency.
pub fn eta_expand(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    m.with_transparency(crate::meta::basic::TransparencyMode::Default, |m| {
        let ty = m.infer_type(e.clone())?;
        m.forall_telescope_reducing(ty, false, false, |m, xs, _| {
            let body = xs.iter().fold(e.clone(), |f, x| Expr::app(f, x.clone()));
            crate::meta::binding::mk_lambda_fvars(
                m,
                &LArray::from_vec(xs.to_vec()),
                body,
                false,
                true,
                false,
                true,
                lean_types::lean::expr::BinderInfo::Implicit,
            )
        })
    })
}

/// `FVarId.hasForwardDeps fvarId`: whether a later local declaration depends on `fvarId`
/// (`localDeclDependsOn`, so a nondependent `let`'s value is not visited).
pub fn fvar_id_has_forward_deps(m: &mut MetaM<'_>, fvar_id: &FVarId) -> MetaResult<bool> {
    let decl = crate::meta::imports::fvar_id_get_decl(m, fvar_id.clone())?;
    let start = crate::data::vocab::local_context::index(&decl).add(&Nat::small(1));
    let lctx = m.lctx().clone();
    let n = crate::data::vocab::local_context::num_indices(lctx.clone());
    let mut i = start;
    while i < n {
        if let Some(other) = crate::data::vocab::local_context::get_at_q(&lctx, &i)
            .get()
            .cloned()
        {
            if crate::meta::expr_def_eq::find_local_decl_depends_on(
                m,
                &other,
                std::slice::from_ref(fvar_id),
            )? {
                return Ok(true);
            }
        }
        i = i.add(&Nat::small(1));
    }
    Ok(false)
}

crate::static_name! {
    C_INSTANTIATE_MVARS = "Meta.instantiateMVars";
}

/// `instantiateMVarsProfiling e`: `instantiateMVars e` in a `Meta.instantiateMVars` trace node
/// (its message the expression), timed as `instantiate metavars` (options read unrestricted).
pub fn instantiate_mvars_profiling(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
    let opts = crate::core::rt::core_m::CoreOps::options(m.inner()).clone();
    let r = crate::meta::imports::profileit_meta(
        m,
        "instantiate metavars",
        &opts,
        Name::anonymous(),
        move |m| {
            let e2 = e.clone();
            let e3 = e.clone();
            let r = crate::core::rt::trace::with_trace_node(
                m,
                C_INSTANTIATE_MVARS.get(),
                crate::core::rt::trace::default_trace_result,
                move |_, _| Ok(crate::m!(e2.clone())),
                move |m| Ok(m.instantiate_mvars(e3)),
                true,
                "",
            )?;
            Ok(Some(r))
        },
    )?;
    Ok(r.expect("profileitM: the action's result"))
}

lean_obj::import! {
    /// `Lean.Core.CoreM.toIO x ctx s` (Lean.CoreM's, compiled): `x` run with the context's
    /// heartbeats started now and its option-derived fields made consistent; the result and the
    /// final state, an exception as a user error.
    fn core_m_to_io(
        x: lean_obj::Obj,
        ctx: lean_obj::Obj,
        s: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> =
        "l_Lean_Core_CoreM_toIO___redArg";
}

/// `PPContext.runCoreM ppCtx x`: `Prod.fst <$> x.toIO ctx s`, the context's options, namespace
/// and open declarations the pretty-printing context's (file `<PrettyPrinter>`, the default file
/// map, every other field its default), the state its environment with the name generator prefix
/// `_pp_uniq`.
pub fn pp_context_run_core_m(
    pp: &lean_types::lean::data::pp_context::PPContext,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::Value as _;
    use lean_types::lean::core_m::{CacheApi as _, DeclNameGeneratorApi as _};
    use lean_types::lean::data::pp_context::PPContextApi as _;
    use slean_rt::containers::PersistentHashMapExt as _;
    use slean_rt::containers::persistent_array::PersistentArrayExt as _;
    let opts = pp.opts().clone();
    let (rec_name, rec_default) = crate::core::rt::imports::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&opts, &rec_name, rec_default);
    let inherited: lean_types::lean_std::data::hash_set::basic::HashSet<Name> =
        lean_obj::Value::from_obj(lean_types::externs::init::system::st::r_ref_get_::<
            lean_obj::Obj,
            lean_obj::Obj,
        >(lean_types::init::system::st::Ref::cast_ref(
            crate::lean_globals::lean::util::trace::INHERITED_TRACE_OPTIONS.get(),
        )));
    let cold = lean_types::lean::core_m::Cold::mk(
        lean_obj::LString::new("<PrettyPrinter>"),
        crate::lean_globals::lean::data::position::INST_INHABITED_FILE_MAP_DEFAULT
            .get()
            .clone(),
        opts.clone(),
        lean_obj::Nat::small(max_rec_depth),
        pp.curr_namespace().clone(),
        pp.open_decls().clone(),
        lean_obj::Nat::small(0),
        crate::env::core_m::get_max_heartbeats(&opts),
        Name::anonymous(),
        slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .clone(),
        lean_types::Option::none(),
        inherited,
    );
    let ctx = lean_types::lean::core_m::Context::mk(
        cold,
        lean_obj::Nat::small(0),
        lean_types::init::prelude::Syntax::missing(),
        crate::env::core_m::option_flags_of_options(&opts),
        false,
        lean_types::lean::core_m::DeprecationCheck::All,
        false,
    );
    let empty_cache_map =
        || lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty();
    let recorded_deps = {
        lean_types::lean::core_m::RecordedDeps::mk(
            lean_obj::LArray::new(),
            crate::lean_globals::lean::data::options::EMPTY
                .get()
                .clone(),
            lean_obj::LArray::new(),
            lean_obj::Nat::small(0),
            lean_obj::Nat::small(0),
            lean_obj::Nat::small(0),
            lean_obj::LArray::new(),
            lean_obj::LArray::new(),
        )
        .into_obj()
    };
    let st = lean_types::lean::core_m::State::mk(pp.env().clone(), slean_init::lean_globals::init::prelude::FIRST_FRONTEND_MACRO_SCOPE
            .get()
            .add(&lean_obj::Nat::small(1)), lean_types::init::meta_types::NameGenerator::mk(
            Name::str(Name::anonymous(), lean_obj::LString::new("_pp_uniq")),
            lean_obj::Nat::small(1),
        ), lean_types::lean::core_m::DeclNameGenerator::mk(
            Name::anonymous(),
            lean_obj::Nat::small(1),
            lean_types::List::nil(),
        ), <lean_types::lean::util::trace::TraceState as lean_types::lean::util::trace::TraceStateApi>::mk(
            0,
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), lean_types::lean::core_m::Cache::mk(empty_cache_map(), empty_cache_map()), lean_obj::Value::from_obj(recorded_deps), crate::lean_globals::lean::message::EMPTY.get().clone(), <lean_types::lean::elab::info_tree::types::InfoState as lean_types::lean::elab::info_tree::types::InfoStateApi>::mk(
            true,
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_hash_map::PersistentHashMap::empty(),
            lean_types::lean::data::persistent_array::PersistentArray::empty(),
        ), lean_obj::LArray::new());
    let r = core_m_to_io(x, ctx.into_obj(), st.into_obj())?;
    // `(a, s)`: the result.
    Ok(
        lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::cast_ref(&r)
            .fst()
            .clone(),
    )
}

/// `PPContext.runMetaM ppCtx x`: `x.run' { lctx := ppCtx.lctx } { mctx := ppCtx.mctx }` run by
/// `PPContext.runCoreM` (`{ lctx }` and `{ mctx }` are the Inhabited defaults with that field).
pub fn pp_context_run_meta_m(
    pp: &lean_types::lean::data::pp_context::PPContext,
    x: lean_obj::Obj,
) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::data::pp_context::PPContextApi as _;
    use lean_types::lean::meta::basic::{ContextApi as _, StateApi as _};
    let ctx = crate::lean_globals::lean::meta::basic::INST_INHABITED_CONTEXT_DEFAULT
        .get()
        .clone()
        .with_lctx(pp.lctx().clone());
    let st = crate::lean_globals::lean::meta::basic::INST_INHABITED_STATE_DEFAULT
        .get()
        .clone()
        .with_mctx(pp.mctx().clone());
    // The contexts and the action are the closure's captures (spec 003 FR13).
    let core_x = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
        vec![ctx.into_obj(), st.into_obj(), x],
        0,
        |core, caps, _| {
            let ctx = lean_types::lean::meta::basic::Context::cast_ref(&caps[0]);
            let st = lean_types::lean::meta::basic::State::cast_ref(&caps[1]).clone();
            let (r, _) = lean_obj::monad::Layer::run(ctx, st, core.reborrow(), |m| {
                lean_obj::closure::Closure::cast_ref(&caps[2]).call(m, vec![])
            });
            r
        },
    );
    use lean_obj::Value as _;
    pp_context_run_core_m(pp, core_x.into_obj())
}

/// `MessageData.ofLazyM f es`: `MessageData.lazy` over Lean's three lambdas, built as the
/// compiled code builds them (`pap`s of the lambdas' boxed forms, which are this module's
/// entries): the message runs `f` in the pretty-printing context, `es` decides
/// `hasSyntheticSorry`, and a missing context gives a fixed message.
pub fn message_data_of_lazy_m(
    f: lean_obj::Obj,
    es: lean_obj::LArray<Expr>,
) -> lean_types::lean::message::MessageData {
    lean_obj::import! {
        pap fn lam_0(f: lean_obj::Obj) -> lean_obj::closure::Closure =
            "l_Lean_MessageData_ofLazyM___lam__0___boxed" / 3;
        pap fn lam_1(es: lean_obj::LArray<Expr>) -> lean_obj::closure::Closure =
            "l_Lean_MessageData_ofLazyM___lam__1___boxed" / 2;
        pap fn lam_2() -> lean_obj::closure::Closure =
            "l_Lean_MessageData_ofLazyM___lam__2___boxed" / 2;
    }
    use lean_obj::Value as _;
    crate::data::vocab::message_format::message_lazy(
        lam_0(f).into_obj(),
        lam_1(es).into_obj(),
        lam_2().into_obj(),
    )
}

/// `MessageData.ofLazyM._lam_0 f ppctx`: `f` run by `PPContext.runMetaM`; an error becomes
/// `[Error pretty printing: <error>]`.
pub fn of_lazy_m_lam_0(f: lean_obj::Obj, ppctx: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let ppctx = lean_types::lean::data::pp_context::PPContext::from_obj(ppctx);
    match pp_context_run_meta_m(&ppctx, f) {
        Ok(msg) => msg,
        Err(ex) => {
            let s = slean_init::system::init::system::io_error::to_string(ex);
            let msg = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(
                        lean_obj::LString::new("[Error pretty printing: "),
                    ),
                    crate::data::vocab::message::message_of_format(Format::text(s)),
                ),
                crate::data::vocab::message_format::string_to_message_data_port(
                    lean_obj::LString::new("]"),
                ),
            );
            msg.into_obj()
        }
    }
}

/// `MessageData.ofLazyM._lam_1 es mctx`: does an expression of `es`, instantiated in `mctx`,
/// have a synthetic sorry.
pub fn of_lazy_m_lam_1(es: &lean_obj::Obj, mctx: lean_obj::Obj) -> u8 {
    use lean_obj::Value as _;
    let es = lean_obj::LArray::<Expr>::cast_ref(es);
    let mctx = lean_types::lean::metavar_context::MetavarContext::from_obj(mctx);
    es.iter().any(|a| {
        let r = crate::meta::imports::instantiate_mvars_core(mctx.clone(), a.clone());
        crate::data::util::sorry::has_synthetic_sorry(r.fst())
    }) as u8
}

/// `MessageData.ofLazyM._lam_2 ()`: `MessageData.lazy`'s message for a missing context.
pub fn of_lazy_m_lam_2(_unit: lean_obj::Obj) -> lean_obj::Obj {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(lean_obj::LString::new(
        "(invalid MessageData.lazy, missing context)",
    )))
    .into_obj()
}

/// `instantiateForallWithParamInfos e args cleanupAnnotations`: each binder's name, type
/// (instantiated with the arguments before it, annotations cleaned up on request) and binder
/// info, `whnf` exposing more binders when needed, and the remaining body (with the arguments
/// since the last `whnf` still loose, as Lean returns it); too many arguments throw.
pub fn instantiate_forall_with_param_infos(
    m: &mut MetaM<'_>,
    e: Expr,
    args: &lean_obj::LArray<Expr>,
    cleanup_annotations: bool,
) -> MetaResult<(Vec<lean_types::lean::meta::basic::ExprParamInfo>, Expr)> {
    instantiate_with_param_infos(m, e, args, cleanup_annotations, false)
}

/// `instantiateLambdaWithParamInfos e args cleanupAnnotations`: Lean's body is
/// `instantiateForallWithParamInfos`'s with `unless e.isLambda` (whnf when not a lambda), while
/// it still matches `forallE` and throws the same message for anything else, a lambda included.
pub fn instantiate_lambda_with_param_infos(
    m: &mut MetaM<'_>,
    e: Expr,
    args: &lean_obj::LArray<Expr>,
    cleanup_annotations: bool,
) -> MetaResult<(Vec<lean_types::lean::meta::basic::ExprParamInfo>, Expr)> {
    instantiate_with_param_infos(m, e, args, cleanup_annotations, true)
}

/// The loop of `instantiateForallWithParamInfos` (whnf unless a forall) and of
/// `instantiateLambdaWithParamInfos` (whnf unless a lambda, `lambda_check`).
fn instantiate_with_param_infos(
    m: &mut MetaM<'_>,
    e: Expr,
    args: &lean_obj::LArray<Expr>,
    cleanup_annotations: bool,
    lambda_check: bool,
) -> MetaResult<(Vec<lean_types::lean::meta::basic::ExprParamInfo>, Expr)> {
    use lean_types::lean::meta::basic::{ExprParamInfo, ExprParamInfoApi as _};
    let mut e = e;
    let mut res = Vec::with_capacity(args.len());
    let mut j = 0usize;
    for i in 0..args.len() {
        let ready = if lambda_check {
            matches!(e.view(), ExprView::Lam { .. })
        } else {
            matches!(e.view(), ExprView::ForallE { .. })
        };
        if !ready {
            let inst = crate::meta::imports::instantiate_rev_range_slice(&e, j, i, args.as_slice());
            e = m.whnf(inst)?;
            j = i;
        }
        let (name, ty, body, bi) = match e.view() {
            ExprView::ForallE {
                binder_name,
                binder_type,
                body,
                binder_info,
            } => (
                binder_name.clone(),
                binder_type.clone(),
                body.clone(),
                binder_info,
            ),
            _ => {
                return crate::meta::imports::throw_error_meta(
                    m,
                    crate::m!(
                        "invalid `instantiateForallWithParams`, too many parameters",
                        crate::core::rt::message::indent_expr(&e)
                    ),
                );
            }
        };
        let ty = crate::meta::imports::instantiate_rev_range_slice(&ty, j, i, args.as_slice());
        let ty = if cleanup_annotations {
            crate::data::vocab::expr2::cleanup_annotations(ty)
        } else {
            ty
        };
        res.push(ExprParamInfo::mk(name, ty, bi));
        e = body;
    }
    Ok((res, e))
}

/// `mapForallTelescope' f forallTerm`: inside the telescope of `forallTerm`'s type,
/// `f type (forallTerm xs)` abstracted back over `xs` (mkLambdaFVars). `with_type` false is
/// `mapForallTelescope f` (`f` gets only the application).
pub fn map_forall_telescope_core(
    m: &mut MetaM<'_>,
    f: lean_obj::Obj,
    forall_term: Expr,
    with_type: bool,
) -> MetaResult<Expr> {
    let ty = m.infer_type(forall_term.clone())?;
    m.forall_telescope(ty, false, |m, xs, ty| {
        let app = xs
            .iter()
            .fold(forall_term, |acc, x| Expr::app(acc, x.clone()));
        let args = if with_type {
            vec![ty.into_obj(), app.into_obj()]
        } else {
            vec![app.into_obj()]
        };
        let r = <lean_obj::closure::Closure as lean_obj::Value>::from_obj(f)
            .call(m, args)
            .map_err(lean_types::lean::exception::Exception::from_obj)?;
        crate::meta::imports::mk_lambda_fvars(
            m,
            &lean_obj::LArray::from_vec(xs.to_vec()),
            <Expr as lean_obj::Value>::from_obj(r),
            false,
            true,
            false,
            true,
            lean_types::lean::expr::BinderInfo::Implicit,
        )
    })
}

/// `Meta.orElse x y` (`x <|> y` at `MetaM`): `x`, or, after an exception `Core.tryCatch` hands
/// over (interrupts and runtime exceptions pass), the state saved before `x` restored and `y`.
pub fn or_else<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    y: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let s = m.save_state()?;
    lean_obj::except::try_catch(m, x, |m, _| {
        m.restore(&s)?;
        y(m)
    })
}

/// The compiled entries.
pub mod exports {
    use lean_obj::{Obj, Value as _};

    /// `instance : Monad MetaM`'s `pure` (`instMonadMetaM._lam_0`): `EST.Out.ok a`.
    #[lean_obj::lean_export("Lean.Meta.instMonadMetaM._lam_0", erased = [0], world, boxed)]
    pub fn inst_monad_meta_m_pure(
        a: Obj,
        _ctx: &Obj,
        _sref: &Obj,
        _cctx: &Obj,
        _csref: &Obj,
    ) -> Obj {
        lean_obj::closure::est_out(Ok(a))
    }

    /// `instance : Monad MetaM`'s `bind` (`instMonadMetaM._lam_1`): `x` run with the four
    /// contexts, then `f a` on its value; an exception passes through.
    #[lean_obj::lean_export("Lean.Meta.instMonadMetaM._lam_1", erased = [0, 1], world, boxed)]
    pub fn inst_monad_meta_m_bind(
        x: Obj,
        f: Obj,
        ctx: &Obj,
        sref: &Obj,
        cctx: &Obj,
        csref: &Obj,
    ) -> Obj {
        let args = |v: Option<Obj>| {
            let mut a: Vec<Obj> = v.into_iter().collect();
            a.extend([
                ctx.clone(),
                sref.clone(),
                cctx.clone(),
                csref.clone(),
                Obj::boxed(0),
            ]);
            a
        };
        let r = lean_obj::closure::Closure::from_obj(x).apply(args(None));
        match lean_obj::closure::decode_est_out(r) {
            Ok(a) => lean_obj::closure::Closure::from_obj(f).apply(args(Some(a))),
            Err(e) => lean_obj::closure::est_out(Err(e)),
        }
    }

    /// `instance : Inhabited (MetaM α) := ⟨fun _ _ => default⟩`'s function
    /// (`instInhabitedMetaM._redArg._lam_0`): `throw default`, the exception
    /// `.error .missing default`.
    #[lean_obj::lean_export("Lean.Meta.instInhabitedMetaM._redArg._lam_0", world, boxed)]
    pub fn inst_inhabited_meta_m_lam(_ctx: &Obj, _sref: &Obj, _cctx: &Obj, _csref: &Obj) -> Obj {
        use lean_types::lean::exception::ExceptionApi as _;
        let ex = lean_types::lean::exception::Exception::error(
            lean_types::init::prelude::Syntax::from_obj(Obj::boxed(0)),
            crate::lean_globals::lean::message::INST_INHABITED_MESSAGE_DATA_DEFAULT
                .get()
                .clone(),
        );
        lean_obj::closure::est_out(Err(ex.into_obj()))
    }

    lean_obj::import! {
        /// `lean_uint64_of_big_nat` (`UInt64.ofNat` of a big number: its value modulo 2^64).
        fn uint64_of_big_nat(n: &Nat) -> u64 = "lean_uint64_of_big_nat";
        // The instances' functions (Rust exports once switched on), as the instances' closures.
        pap fn beq_expr_config_cache_key_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instBEqExprConfigCacheKey___lam__0___boxed" / 2;
        pap fn hash_expr_config_cache_key_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instHashableExprConfigCacheKey___private__1___boxed" / 1;
        pap fn hash_info_cache_key_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instHashableInfoCacheKey___private__1___boxed" / 1;
        pap fn hash_def_eq_cache_key_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instHashableDefEqCacheKey___private__1___boxed" / 1;
    }

    fn expr_hash(e: &lean_types::lean::expr::Expr) -> u64 {
        <lean_types::lean::expr::kinds::Expr as lean_obj::HashEq>::lean_hash(e.obj())
    }

    /// `instance : BEq ExprConfigCacheKey`'s `beq` (`instBEqExprConfigCacheKey._lam_0`):
    /// `Expr.equal a.expr b.expr && a.configKey == b.configKey`.
    #[lean_obj::lean_export("Lean.Meta.instBEqExprConfigCacheKey._lam_0", boxed)]
    pub fn inst_beq_expr_config_cache_key_lam(a: &Obj, b: &Obj) -> u8 {
        use lean_types::lean::meta::basic::ExprConfigCacheKey as K;
        let (a, b) = (K::cast_ref(a).view(), K::cast_ref(b).view());
        (slean_leanobj::expr_eq::expr_equal(a.expr, b.expr) && a.config_key == b.config_key) as u8
    }

    /// `instBEqExprConfigCacheKey`: `⟨beq⟩`, the closure of the function above.
    #[lean_obj::lean_export("Lean.Meta.instBEqExprConfigCacheKey", module = "Lean.Meta.Basic")]
    pub fn inst_beq_expr_config_cache_key() -> Obj {
        beq_expr_config_cache_key_pap().into_obj()
    }

    /// `instance : Hashable ExprConfigCacheKey`'s `hash`: `mixHash (hash expr) (hash configKey)`.
    #[lean_obj::lean_export("Lean.Meta.instHashableExprConfigCacheKey._private_1", boxed)]
    pub fn hash_expr_config_cache_key(
        k: &lean_types::lean::meta::basic::ExprConfigCacheKey,
    ) -> u64 {
        let k = k.view();
        lean_types::hash_eq::mix_hash(expr_hash(k.expr), k.config_key)
    }

    /// `instHashableExprConfigCacheKey`: `⟨hash⟩`.
    #[lean_obj::lean_export("Lean.Meta.instHashableExprConfigCacheKey", module = "Lean.Meta.Basic")]
    pub fn inst_hashable_expr_config_cache_key() -> Obj {
        hash_expr_config_cache_key_pap().into_obj()
    }

    /// `instance : Hashable InfoCacheKey`'s `hash`:
    /// `mixHash (hash configKey) <| mixHash (hash expr) (hash nargs?)`, with `hash none = 11` and
    /// `hash (some n) = mixHash (UInt64.ofNat n) 13`.
    #[lean_obj::lean_export("Lean.Meta.instHashableInfoCacheKey._private_1", boxed)]
    pub fn hash_info_cache_key(k: &lean_types::lean::meta::basic::InfoCacheKey) -> u64 {
        let k = k.view();
        let nargs = match k.nargs_q.get() {
            None => 11,
            Some(n) => {
                let v = n.to_u64().unwrap_or_else(|| uint64_of_big_nat(n));
                lean_types::hash_eq::mix_hash(v, 13)
            }
        };
        lean_types::hash_eq::mix_hash(
            k.config_key,
            lean_types::hash_eq::mix_hash(expr_hash(k.expr), nargs),
        )
    }

    /// `instHashableInfoCacheKey`: `⟨hash⟩`.
    #[lean_obj::lean_export("Lean.Meta.instHashableInfoCacheKey", module = "Lean.Meta.Basic")]
    pub fn inst_hashable_info_cache_key() -> Obj {
        hash_info_cache_key_pap().into_obj()
    }

    /// `instance : Hashable DefEqCacheKey`'s `hash`:
    /// `mixHash (hash lhs) <| mixHash (hash rhs) (hash configKey)`.
    #[lean_obj::lean_export("Lean.Meta.instHashableDefEqCacheKey._private_1", boxed)]
    pub fn hash_def_eq_cache_key(k: &lean_types::lean::meta::basic::DefEqCacheKey) -> u64 {
        let k = k.view();
        lean_types::hash_eq::mix_hash(
            expr_hash(k.lhs),
            lean_types::hash_eq::mix_hash(expr_hash(k.rhs), k.config_key),
        )
    }

    /// `instHashableDefEqCacheKey`: `⟨hash⟩`.
    #[lean_obj::lean_export("Lean.Meta.instHashableDefEqCacheKey", module = "Lean.Meta.Basic")]
    pub fn inst_hashable_def_eq_cache_key() -> Obj {
        hash_def_eq_cache_key_pap().into_obj()
    }

    lean_obj::import! {
        // The instance's function: the lambda above (a Rust export once switched on).
        pap fn inst_inhabited_meta_m_pap() -> lean_obj::closure::Closure =
            "l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed" / 5;
    }

    /// `instInhabitedMetaM._redArg`: the instance's `default`, the lambda above.
    #[lean_obj::lean_export("Lean.Meta.instInhabitedMetaM._redArg", world, boxed)]
    pub fn inst_inhabited_meta_m_red_arg() -> Obj {
        inst_inhabited_meta_m_pap().into_obj()
    }

    /// `instance : Inhabited (MetaM α)` (the structure is its one field, unboxed).
    #[lean_obj::lean_export("Lean.Meta.instInhabitedMetaM", erased = [0])]
    pub fn inst_inhabited_meta_m() -> lean_types::init::prelude::Inhabited<Obj> {
        lean_types::init::prelude::Inhabited::from_obj(inst_inhabited_meta_m_red_arg())
    }

    /// `MetaM.toIO x ctxCore sCore ctx s`: `(x.run ctx s).toIO ctxCore sCore` (Lean.CoreM's
    /// compiled `CoreM.toIO`), reshaped to the value, the Core state and the Meta state.
    #[lean_obj::lean_export("Lean.Meta.MetaM.toIO", erased = [0], io, boxed, red_arg(x1, x2, x3, x4, x5, void), red_arg_boxed)]
    pub fn meta_m_to_io(
        x: lean_obj::Obj,
        ctx_core: lean_types::lean::core_m::Context,
        s_core: lean_types::lean::core_m::State,
        ctx: lean_types::lean::meta::basic::Context,
        s: lean_types::lean::meta::basic::State,
    ) -> Result<
        lean_types::Prod<
            lean_obj::Obj,
            lean_types::Prod<lean_types::lean::core_m::State, lean_types::lean::meta::basic::State>,
        >,
        lean_types::init::system::io_error::Error,
    > {
        use lean_obj::Value as _;
        let run = lean_obj::closure::Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
            vec![x, ctx.into_obj(), s.into_obj()],
            0,
            |core, caps, _| {
                meta_m_run(
                    core,
                    caps[0].clone(),
                    lean_types::lean::meta::basic::Context::cast_ref(&caps[1]).clone(),
                    lean_types::lean::meta::basic::State::cast_ref(&caps[2]).clone(),
                )
                .map(lean_obj::Value::into_obj)
                .map_err(lean_obj::Value::into_obj)
            },
        );
        let out = super::core_m_to_io(run.into_obj(), ctx_core.into_obj(), s_core.into_obj())?;
        let p = lean_types::Prod::<
            lean_types::Prod<lean_obj::Obj, lean_types::lean::meta::basic::State>,
            lean_types::lean::core_m::State,
        >::from_obj(out);
        Ok(lean_types::Prod::new(
            p.fst().fst().clone(),
            lean_types::Prod::new(p.snd().clone(), p.fst().snd().clone()),
        ))
    }
    /// `withLocalDeclNoLocalInstanceUpdate name bi type x`: a fresh free variable declared in the
    /// local context only (no local-instance check), `x` applied to it.
    #[lean_obj::lean_export("Lean.Meta.withLocalDeclNoLocalInstanceUpdate", erased = [0], boxed, red_arg(x1, x2, x3, x4, x5 borrowed, x6 borrowed, x7 borrowed, x8 borrowed, void), red_arg_boxed, repr(x2 = u8))]
    pub fn with_local_decl_no_local_instance_update(
        m: &mut MetaM<'_>,
        name: Name,
        bi: lean_types::lean::expr::BinderInfo,
        ty: Expr,
        x: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        let fvar_id = m.mk_fresh_fvar_id();
        let lctx = crate::meta::imports::local_context_mk_local_decl(
            m.lctx().clone(),
            fvar_id.clone(),
            name,
            ty,
            bi,
            0,
        );
        let fvar = Expr::fvar(fvar_id);
        m.with_lctx(lctx, |m| {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
                .call(m, vec![lean_obj::Value::into_obj(fvar)])
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }

    /// `MetaM.run x ctx s`: the Lean action run in `CoreM` with that context and state, its value
    /// and final state.
    #[lean_obj::lean_export("Lean.Meta.MetaM.run", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn meta_m_run(
        core: &mut crate::core::rt::core_m::CoreM<'_>,
        x: lean_obj::Obj,
        ctx: lean_types::lean::meta::basic::Context,
        s: lean_types::lean::meta::basic::State,
    ) -> crate::core::rt::core_m::CoreResult<
        lean_types::Prod<lean_obj::Obj, lean_types::lean::meta::basic::State>,
    > {
        use lean_obj::monad::MonadHandle as _;
        let (r, s) = lean_obj::monad::Layer::run(&ctx, s, core.reborrow(), |m2| {
            let mut m3 = m2.reborrow();
            let m: &mut MetaM<'_> = &mut m3;
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
                .call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        });
        Ok(lean_types::Prod::new(r?, s))
    }
    /// `MetaM.run' x ctx s`: `MetaM.run`'s value.
    #[lean_obj::lean_export("Lean.Meta.MetaM.run'", erased = [0], boxed, red_arg(x1, x2, x3, x4 borrowed, x5 borrowed, void), red_arg_boxed)]
    pub fn meta_m_run_prime(
        core: &mut crate::core::rt::core_m::CoreM<'_>,
        x: lean_obj::Obj,
        ctx: lean_types::lean::meta::basic::Context,
        s: lean_types::lean::meta::basic::State,
    ) -> crate::core::rt::core_m::CoreResult<lean_obj::Obj> {
        Ok(meta_m_run(core, x, ctx, s)?.fst().clone())
    }

    /// `instantiateLambdaWithParamInfos e args cleanupAnnotations`.
    #[lean_obj::lean_export("Lean.Meta.instantiateLambdaWithParamInfos", boxed)]
    pub fn instantiate_lambda_with_param_infos(
        m: &mut MetaM<'_>,
        e: Expr,
        args: &lean_obj::LArray<Expr>,
        cleanup_annotations: bool,
    ) -> MetaResult<
        lean_types::Prod<lean_obj::LArray<lean_types::lean::meta::basic::ExprParamInfo>, Expr>,
    > {
        let (res, e) = super::instantiate_lambda_with_param_infos(m, e, args, cleanup_annotations)?;
        Ok(lean_types::Prod::new(lean_obj::LArray::from_vec(res), e))
    }
    /// `Meta.orElse x y`: [`super::or_else`] over the two Lean actions.
    #[lean_obj::lean_export("Lean.Meta.orElse", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn or_else(
        m: &mut MetaM<'_>,
        x: lean_obj::Obj,
        y: lean_obj::Obj,
    ) -> MetaResult<lean_obj::Obj> {
        super::or_else(
            m,
            |m| {
                <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&x)
                    .call(m, Vec::new())
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
            |m| {
                <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&y)
                    .call(m, vec![lean_obj::Obj::boxed(0)])
                    .map_err(lean_types::lean::exception::Exception::from_obj)
            },
        )
    }

    /// `mapForallTelescope' f forallTerm`.
    #[lean_obj::lean_export("Lean.Meta.mapForallTelescope'", boxed)]
    pub fn map_forall_telescope_prime(
        m: &mut MetaM<'_>,
        f: lean_obj::Obj,
        forall_term: Expr,
    ) -> MetaResult<Expr> {
        super::map_forall_telescope_core(m, f, forall_term, true)
    }
    /// `mapForallTelescope f forallTerm`.
    #[lean_obj::lean_export("Lean.Meta.mapForallTelescope", boxed)]
    pub fn map_forall_telescope(
        m: &mut MetaM<'_>,
        f: lean_obj::Obj,
        forall_term: Expr,
    ) -> MetaResult<Expr> {
        super::map_forall_telescope_core(m, f, forall_term, false)
    }

    /// `instantiateForallWithParamInfos e args cleanupAnnotations`.
    #[lean_obj::lean_export("Lean.Meta.instantiateForallWithParamInfos", boxed)]
    pub fn instantiate_forall_with_param_infos(
        m: &mut MetaM<'_>,
        e: Expr,
        args: &lean_obj::LArray<Expr>,
        cleanup_annotations: bool,
    ) -> MetaResult<
        lean_types::Prod<lean_obj::LArray<lean_types::lean::meta::basic::ExprParamInfo>, Expr>,
    > {
        let (res, e) = super::instantiate_forall_with_param_infos(m, e, args, cleanup_annotations)?;
        Ok(lean_types::Prod::new(lean_obj::LArray::from_vec(res), e))
    }

    #[lean_obj::lean_export("Lean.Meta.instantiateMVarsProfiling", boxed)]
    pub fn instantiate_mvars_profiling(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::instantiate_mvars_profiling(m, e)
    }

    #[lean_obj::lean_export("Lean.PPContext.runCoreM", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
    pub fn pp_context_run_core_m(
        pp: lean_types::lean::data::pp_context::PPContext,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        super::pp_context_run_core_m(&pp, x)
    }
    #[lean_obj::lean_export("Lean.PPContext.runMetaM", erased = [0], io, boxed, red_arg(x1, x2, void), red_arg_boxed)]
    pub fn pp_context_run_meta_m(
        pp: lean_types::lean::data::pp_context::PPContext,
        x: lean_obj::Obj,
    ) -> Result<lean_obj::Obj, lean_types::init::system::io_error::Error> {
        super::pp_context_run_meta_m(&pp, x)
    }

    #[lean_obj::lean_export("Lean.MessageData.ofLazyM")]
    pub fn message_data_of_lazy_m(
        f: lean_obj::Obj,
        es: lean_obj::LArray<Expr>,
    ) -> lean_types::lean::message::MessageData {
        super::message_data_of_lazy_m(f, es)
    }
    #[lean_obj::lean_export("Lean.MessageData.ofLazyM._lam_0", world, boxed)]
    pub fn of_lazy_m_lam_0(f: lean_obj::Obj, ppctx: lean_obj::Obj) -> lean_obj::Obj {
        super::of_lazy_m_lam_0(f, ppctx)
    }
    #[lean_obj::lean_export("Lean.MessageData.ofLazyM._lam_1", boxed)]
    pub fn of_lazy_m_lam_1(es: &lean_obj::Obj, mctx: lean_obj::Obj) -> u8 {
        super::of_lazy_m_lam_1(es, mctx)
    }
    #[lean_obj::lean_export("Lean.MessageData.ofLazyM._lam_2", world, boxed)]
    pub fn of_lazy_m_lam_2(unit: lean_obj::Obj) -> lean_obj::Obj {
        super::of_lazy_m_lam_2(unit)
    }

    #[lean_obj::lean_export("Lean.FVarId.hasForwardDeps", boxed)]
    pub fn fvar_id_has_forward_deps(m: &mut MetaM<'_>, fvar_id: FVarId) -> MetaResult<bool> {
        super::fvar_id_has_forward_deps(m, &fvar_id)
    }

    #[lean_obj::lean_export("Lean.Meta.getPPContext", boxed)]
    pub fn get_pp_context(
        m: &mut MetaM<'_>,
    ) -> MetaResult<lean_types::lean::data::pp_context::PPContext> {
        Ok(super::get_pp_context(m))
    }
    #[lean_obj::lean_export("Lean.Meta.ppExprWithInfos", boxed)]
    pub fn pp_expr_with_infos(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::lean::util::pp_ext::FormatWithInfos> {
        Ok(super::pp_expr_with_infos(m, e))
    }
    #[lean_obj::lean_export("Lean.Meta.ppExpr", boxed)]
    pub fn pp_expr(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<lean_types::init::data::format::basic::Format> {
        Ok(super::pp_expr(m, e))
    }
    #[lean_obj::lean_export("Lean.Meta.setInlineAttribute", boxed, repr(x1 = u8))]
    pub fn set_inline_attribute(
        m: &mut MetaM<'_>,
        decl_name: Name,
        kind: lean_types::lean::compiler::inline_attrs::InlineAttributeKind,
    ) -> MetaResult<()> {
        super::set_inline_attribute(m, decl_name, kind as u8)
    }
    #[lean_obj::lean_export("Lean.Meta.etaExpand", boxed)]
    pub fn eta_expand(m: &mut MetaM<'_>, e: Expr) -> MetaResult<Expr> {
        super::eta_expand(m, e)
    }

    #[lean_obj::lean_export("Lean.FVarId.throwUnknown", erased = [0], boxed, red_arg(x1, x2 borrowed, x3 borrowed, void), red_arg_boxed)]
    pub fn fvar_id_throw_unknown(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        id: lean_types::lean::expr::FVarId,
    ) -> Result<lean_obj::Obj, lean_types::lean::exception::Exception> {
        super::fvar_id_throw_unknown(c, &id)
    }
    #[lean_obj::lean_export("Lean.Expr.replaceFVarsM", boxed)]
    pub fn replace_fvars_m(
        m: &mut MetaM<'_>,
        e: Expr,
        fvars: &lean_obj::LArray<Expr>,
        vs: &lean_obj::LArray<Expr>,
    ) -> MetaResult<Expr> {
        super::replace_fvars_m(m, e, fvars, vs)
    }

    #[lean_obj::lean_export("Lean.Meta.throwIsDefEqStuck", erased = [0], boxed, red_arg(void), red_arg_boxed)]
    pub fn throw_is_def_eq_stuck_obj(_m: &mut MetaM<'_>) -> MetaResult<lean_obj::Obj> {
        super::throw_is_def_eq_stuck()
    }

    #[lean_obj::lean_export("Lean.Meta.getTheoremInfo", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn get_theorem_info(
        m: &mut MetaM<'_>,
        info: ConstantInfo,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(super::get_theorem_info(
            m, &info,
        )))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.getDefInfoTemp", boxed)]
    pub fn get_def_info_temp(
        m: &mut MetaM<'_>,
        info: ConstantInfo,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(super::get_def_info_temp(
            m, &info,
        )))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.getConstTemp?", boxed)]
    pub fn get_const_temp_q(
        m: &mut MetaM<'_>,
        const_name: Name,
    ) -> MetaResult<lean_types::Option<ConstantInfo>> {
        Ok(lean_types::Option::from_option(super::get_const_temp_q(
            m,
            &const_name,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.isClassQuickConst?", boxed)]
    pub fn is_class_quick_const_q(
        m: &mut MetaM<'_>,
        const_name: Name,
    ) -> MetaResult<lean_types::lean::data::l_option::LOption<Name>> {
        Ok(to_lean_loption(super::is_class_quick_const_q(
            m,
            &const_name,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.isClassQuick?", boxed)]
    pub fn is_class_quick_q(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<lean_types::lean::data::l_option::LOption<Name>> {
        Ok(to_lean_loption(m.is_class_quick(&ty)?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.isClassApp?", boxed, red_arg(x0 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn is_class_app_q(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(m.is_class_app(ty)))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.isClassExpensive?", boxed)]
    pub fn is_class_expensive_q(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(m.is_class_expensive(ty)?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.isClassImp?", boxed)]
    pub fn is_class_imp_q(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(m.is_class_imp(ty)?))
    }
    #[lean_obj::lean_export("Lean.Meta.isClass?", boxed)]
    pub fn is_class_q(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(m.is_class(ty)?))
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.getZetaDeltaFVarIds", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_zeta_delta_fvar_ids(m: &mut MetaM<'_>) -> MetaResult<TreeSet<FVarId>> {
        Ok(super::get_zeta_delta_fvar_ids(m))
    }
    #[lean_obj::lean_export("Lean.Meta.addZetaDeltaFVarId", boxed, red_arg(x0, x2 borrowed, void), red_arg_boxed)]
    pub fn add_zeta_delta_fvar_id(m: &mut MetaM<'_>, fvar_id: FVarId) -> MetaResult<()> {
        super::add_zeta_delta_fvar_id(m, fvar_id);
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.getLocalDeclFromUserName", boxed)]
    pub fn get_local_decl_from_user_name(
        m: &mut MetaM<'_>,
        user_name: Name,
    ) -> MetaResult<LocalDecl> {
        super::get_local_decl_from_user_name(m, &user_name)
    }
    #[lean_obj::lean_export("Lean.Meta.getFVarFromUserName", boxed)]
    pub fn get_fvar_from_user_name(m: &mut MetaM<'_>, user_name: Name) -> MetaResult<Expr> {
        super::get_fvar_from_user_name(m, &user_name)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instantiateForallAux", boxed)]
    pub fn instantiate_forall_aux(
        m: &mut MetaM<'_>,
        ps: &LArray<Expr>,
        i: Nat,
        e: Expr,
    ) -> MetaResult<Expr> {
        let ps: Vec<Expr> = ps.iter().cloned().collect();
        super::instantiate_forall_aux(m, &ps, i.to_u64().map_or(usize::MAX, |i| i as usize), e)
    }
    #[lean_obj::lean_export("Lean.Meta.instantiateForall", boxed)]
    pub fn instantiate_forall(m: &mut MetaM<'_>, e: Expr, ps: &LArray<Expr>) -> MetaResult<Expr> {
        let ps: Vec<Expr> = ps.iter().cloned().collect();
        super::instantiate_forall_aux(m, &ps, 0, e)
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Basic.0.Lean.Meta.instantiateLambdaAux", boxed)]
    pub fn instantiate_lambda_aux(
        m: &mut MetaM<'_>,
        ps: &LArray<Expr>,
        i: Nat,
        e: Expr,
    ) -> MetaResult<Expr> {
        let ps: Vec<Expr> = ps.iter().cloned().collect();
        super::instantiate_lambda_aux(m, &ps, i.to_u64().map_or(usize::MAX, |i| i as usize), e)
    }
    #[lean_obj::lean_export("Lean.Meta.instantiateLambda", boxed)]
    pub fn instantiate_lambda(m: &mut MetaM<'_>, e: Expr, ps: &LArray<Expr>) -> MetaResult<Expr> {
        let ps: Vec<Expr> = ps.iter().cloned().collect();
        super::instantiate_lambda_aux(m, &ps, 0, e)
    }
    #[lean_obj::lean_export("Lean.Meta.mkFunUnit", boxed, red_arg(x0, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
    pub fn mk_fun_unit(m: &mut MetaM<'_>, a: Expr) -> MetaResult<Expr> {
        super::mk_fun_unit(m, a)
    }
    #[lean_obj::lean_export("Lean.Meta.isInductivePredicateVal", boxed)]
    pub fn is_inductive_predicate_val(
        m: &mut MetaM<'_>,
        ind_val: InductiveVal,
    ) -> MetaResult<bool> {
        super::is_inductive_predicate_val(m, &ind_val)
    }
    #[lean_obj::lean_export("Lean.Meta.isInductivePredicate?", boxed)]
    pub fn is_inductive_predicate_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> MetaResult<lean_types::Option<InductiveVal>> {
        Ok(lean_types::Option::from_option(
            super::is_inductive_predicate_q(m, &decl_name)?,
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.isInductivePredicate", boxed)]
    pub fn is_inductive_predicate(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<bool> {
        Ok(super::is_inductive_predicate_q(m, &decl_name)?.is_some())
    }
    #[lean_obj::lean_export("Lean.Meta.sortFVarIds", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
    pub fn sort_fvar_ids(
        m: &mut MetaM<'_>,
        fvar_ids: LArray<FVarId>,
    ) -> MetaResult<LArray<FVarId>> {
        Ok(LArray::from_vec(super::sort_fvar_ids(m, &fvar_ids)))
    }
    #[lean_obj::lean_export("Lean.Meta.getParamNames", boxed)]
    pub fn get_param_names(m: &mut MetaM<'_>, decl_name: Name) -> MetaResult<LArray<Name>> {
        Ok(LArray::from_vec(super::get_param_names(m, &decl_name)?))
    }
    #[lean_obj::lean_export("Lean.Meta.getConfigWithKey", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
    pub fn get_config_with_key(m: &mut MetaM<'_>) -> MetaResult<ConfigWithKey> {
        Ok(super::get_config_with_key(m))
    }
    #[lean_obj::lean_export("Lean.Meta.isDefEq", boxed)]
    pub fn is_def_eq(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        crate::meta::meta_basic::is_expr_def_eq(m, t, s)
    }
    #[lean_obj::lean_export("Lean.Meta.isDefEqGuarded", boxed)]
    pub fn is_def_eq_guarded(m: &mut MetaM<'_>, t: Expr, s: Expr) -> MetaResult<bool> {
        crate::meta::meta_basic::is_expr_def_eq_guarded(m, t, s)
    }
}
