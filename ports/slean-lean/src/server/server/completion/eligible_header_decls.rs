//! Port of `Lean.Server.Completion.EligibleHeaderDecls`
//! (`src/Lean/Server/Completion/EligibleHeaderDecls.lean`): the declarations completion may
//! offer, the header's cached once. The cache is a `builtin_initialize` mutex
//! (compiler-ir's); `forEligibleDeclsM` is plain Rust over the caller's dictionaries.

use crate::meta::basic::MetaOps;
use crate::server::server::file_worker::utils::atomically;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Persistent, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::const_map::ConstMapApi;
use lean_types::lean::data::lsp::language_features::{
    CompletionItemKind, CompletionItemTag, CompletionItemTagApi,
};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::expr::ExprView;
use lean_types::lean::server::completion::eligible_header_decls::{EligibleDecl, EligibleDeclApi};
use lean_types::lean_std::data::hash_map::basic::HashMap;
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use lean_types::{Boxed, Option as LOption};
use slean_rt::containers::hash_map::HashMapExt;
use slean_rt::containers::phash_map::PersistentHashMapExt;

type EligibleHeaderDecls = HashMap<Name, EligibleDecl>;

/// `getConstInfo n` at `MetaM`: runtime's (`crate::core::rt::monad_env`).
fn get_const_info(m: &mut MetaM<'_>, n: Name) -> Result<ConstantInfo, Exception> {
    crate::core::rt::monad_env::get_const_info(m, n)
}

/// `isEnumType declName` (`Lean/MonadEnv.lean`) at `MetaM`.
fn is_enum_type(m: &mut MetaM<'_>, decl_name: &Name) -> Result<bool, Exception> {
    let info = get_const_info(m, decl_name.clone())?;
    let ConstantInfoView::InductInfo { val } = info.view() else {
        return Ok(false);
    };
    let ty = val.to_constant_val().r#type().clone();
    let num_type_formers =
        val.all().iter().count() as u64 + val.num_nested().to_u64().unwrap_or(u64::MAX);
    if !(!crate::data::vocab::expr::is_prop(&ty)
        && num_type_formers == 1
        && val.num_indices().is_zero()
        && val.num_params().is_zero()
        && val.ctors().iter().next().is_some()
        && !val.is_rec()
        && !val.is_unsafe())
    {
        return Ok(false);
    }
    let ctors: Vec<Name> = val.ctors().iter().cloned().collect();
    for ctor in ctors {
        let ci = get_const_info(m, ctor)?;
        let ConstantInfoView::CtorInfo { val } = ci.view() else {
            return Ok(false);
        };
        if !val.num_fields().is_zero() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `isProjectionFn declName` at `MetaM`: `(getEnv).isProjectionFn declName`.
fn is_projection_fn(env: LeanEnvironment, decl_name: &Name) -> bool {
    crate::core::proj_fns::is_projection_fn(env, decl_name.clone())
}

/// `Lean.Server.Completion.getCompletionKindForDecl constInfo` (MetaM).
pub fn get_completion_kind_for_decl(
    m: &mut MetaM<'_>,
    const_info: &ConstantInfo,
) -> Result<CompletionItemKind, Exception> {
    let name = crate::data::vocab::declaration::ci_name(const_info);
    let known = kind_as_it_stands(&m.env(), &name, const_info);
    known.map_or_else(|| kind_by_its_terms(m, &name, const_info), Ok)
}

/// [`get_completion_kind_for_decl`] where the environment and the type as it stands say it: nothing of an inductive type that's no class,
/// nor of what has a type that `whnf` may change. It leaves a `∀`, a sort, and an inductive type with its arguments.
fn kind_as_it_stands(
    env: &LeanEnvironment,
    name: &Name,
    info: &ConstantInfo,
) -> Option<CompletionItemKind> {
    use crate::data::vocab::declaration::{ci_type, is_ctor, is_inductive};
    if is_ctor(info) {
        Some(CompletionItemKind::Constructor)
    } else if is_inductive(info) {
        crate::env::class::is_class(env, name).then_some(CompletionItemKind::Class)
    } else if crate::core::original_const_kind::was_originally_theorem(env.clone(), name.clone()) {
        Some(CompletionItemKind::Event)
    } else if is_projection_fn(env.clone(), name) {
        Some(CompletionItemKind::Field)
    } else {
        let ty = ci_type(info);
        match ty.view() {
            ExprView::ForallE { .. } => return Some(CompletionItemKind::Function),
            ExprView::Sort { .. } => return Some(CompletionItemKind::Constant),
            _ => {}
        }
        let ExprView::Const { decl_name, .. } = crate::data::vocab::expr::app_fn(&ty).view() else {
            return None;
        };
        let of = crate::env::environment::find(env, decl_name, false)?;
        is_inductive(&of).then_some(CompletionItemKind::Constant)
    }
}

/// [`get_completion_kind_for_decl`] of the others.
fn kind_by_its_terms(
    m: &mut MetaM<'_>,
    name: &Name,
    info: &ConstantInfo,
) -> Result<CompletionItemKind, Exception> {
    if crate::data::vocab::declaration::is_inductive(info) {
        return Ok(match is_enum_type(m, name)? {
            true => CompletionItemKind::Enum,
            false => CompletionItemKind::Struct,
        });
    }
    // `withTheReader Core.Context ({ · with maxHeartbeats := 0 })`.
    let core_ctx = m.inner().ctx().clone();
    let cold = core_ctx
        .to_cold()
        .clone()
        .with_max_heartbeats(Nat::small(0));
    let core_ctx = core_ctx.with_to_cold(cold);
    let ty = crate::data::vocab::declaration::ci_type(info);
    let mut m2 = m.map_inner(|core| core.rebind(&core_ctx));
    let t = m2.whnf(ty)?;
    Ok(match matches!(t.view(), ExprView::ForallE { .. }) {
        true => CompletionItemKind::Function,
        false => CompletionItemKind::Constant,
    })
}

/// `Lean.Server.Completion.getCompletionTagsForDecl declName` (MetaM).
pub fn get_completion_tags_for_decl(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Result<LArray<CompletionItemTag>, Exception> {
    let deprecated = crate::elab::linter::deprecated::is_deprecated(&m.env(), &decl_name);
    Ok(completion_tags(deprecated))
}

fn completion_tags(deprecated: bool) -> LArray<CompletionItemTag> {
    LArray::from_vec(match deprecated {
        true => vec![CompletionItemTag::deprecated()],
        false => Vec::new(),
    })
}

/// `pure x` in `MetaM`.
fn pure_meta(x: Obj) -> Obj {
    let x = Shared::new(x);
    Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |_, _| Ok(x.get().clone()))
        .into_obj()
}

/// spec 042 FR14: of each of `entries` whether completion offers it, as what ([`kind_as_it_stands`]) and whether it's deprecated. On as
/// many threads as the process's budget lends: with `import Mathlib` these are 800,000 declarations, and somebody waits for it.
fn offers_of(
    env: &LeanEnvironment,
    entries: &[(Name, ConstantInfo)],
) -> Vec<Option<(Option<CompletionItemKind>, bool)>> {
    let of = |env: &LeanEnvironment, name: &Name, info: &ConstantInfo| {
        crate::meta::completion_name::allow_completion(env, name).then(|| {
            let deprecated = crate::elab::linter::deprecated::is_deprecated(env, name);
            (kind_as_it_stands(env, name, info), deprecated)
        })
    };
    // (what an import read is never freed, and any thread may look at it)
    let kept = entries.iter();
    let kept = kept.map(|(n, c)| Some((Persistent::of(n)?, Persistent::of(c)?)));
    let Some(kept) = kept.collect::<Option<Vec<_>>>() else {
        return entries.iter().map(|(n, c)| of(env, n, c)).collect();
    };
    const AT_ONCE: usize = 512;
    let (env, session) = (Shared::new(env.clone()), lean_obj::session::current());
    let some = |i: usize| {
        let _bound = session.clone().map(lean_obj::session::bind);
        let some = &kept[i * AT_ONCE..((i + 1) * AT_ONCE).min(kept.len())];
        let some = some.iter().map(|(n, c)| of(env.get(), n.get(), c.get()));
        some.collect::<Vec<_>>()
    };
    slean_base::concurrency::par_map(kept.len().div_ceil(AT_ONCE), some).concat()
}

/// `Lean.Server.Completion.getEligibleHeaderDecls env` (MetaM): the header's declarations
/// completion may offer, computed once.
pub fn get_eligible_header_decls(
    m: &mut MetaM<'_>,
    env: LeanEnvironment,
) -> Result<EligibleHeaderDecls, Exception> {
    let mutex = crate::lean_globals::lean::server::completion::eligible_header_decls::ELIGIBLE_HEADER_DECLS_MUTEX.get();
    atomically(mutex, |r| {
        if let Some(cached) = r.get().get() {
            return Ok(cached.clone());
        }
        // `map₁` holds the header's declarations.
        slean_rt::containers::asked::everything("every declaration that a completion can have");
        let constants = crate::env::environment::all_constants(env.clone());
        // v4.37's `map₁` is the imported constants' tries (`ImportedConsts.foldl`).
        let entries: Vec<(Name, ConstantInfo)> = slean_rt::containers::const_trie::fold(
            lean_obj::Value::as_obj(constants.map1()),
            Vec::new(),
            |mut acc, k, v| {
                acc.push((k.clone(), ConstantInfo::cast_ref(v).clone()));
                acc
            },
        );
        let offers = offers_of(&env, &entries);
        // (one action for each kind, and one for each list of tags)
        let mut kinds: Vec<(CompletionItemKind, Obj)> = Vec::new();
        let tags =
            [false, true].map(|deprecated| pure_meta(completion_tags(deprecated).into_obj()));
        let mut eligible = EligibleHeaderDecls::empty();
        for ((decl_name, c), offer) in entries.into_iter().zip(offers) {
            let Some((kind, deprecated)) = offer else {
                continue;
            };
            let kind = match kind {
                Some(kind) => kind,
                None => kind_by_its_terms(m, &decl_name, &c)?,
            };
            let known = kinds.iter().position(|(k, _)| *k == kind);
            let at = known.unwrap_or_else(|| {
                kinds.push((kind, pure_meta(Boxed::new(kind).into_obj())));
                kinds.len() - 1
            });
            let (kind, tags) = (kinds[at].1.clone(), tags[usize::from(deprecated)].clone());
            eligible = eligible.insert(decl_name, EligibleDecl::mk(c, kind, tags));
        }
        r.set(LOption::some(eligible.clone()));
        Ok(eligible)
    })
}

/// `Lean.Server.Completion.allowCompletion eligibleHeaderDecls env declName`.
pub fn allow_completion(
    eligible_header_decls: &EligibleHeaderDecls,
    env: LeanEnvironment,
    decl_name: Name,
) -> bool {
    eligible_header_decls.contains(&decl_name)
        || (lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, ConstantInfo>::cast_ref(
            crate::env::environment::all_constants(env.clone()).map2(),
        )
        .contains(&decl_name)
            && crate::meta::completion_name::exports::allow_completion(env, decl_name))
}

/// `builtin_initialize eligibleHeaderDeclsMutex : Std.Mutex (Option EligibleHeaderDecls) ←
/// Std.Mutex.new none`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Server.Completion.EligibleHeaderDecls.0.Lean.Server.Completion.initFn._@.Lean.Server.Completion.EligibleHeaderDecls.1911833064._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_eligible_header_decls_mutex() -> Result<
    lean_types::lean_std::sync::mutex::Mutex<lean_types::Option<HashMap<Name, EligibleDecl>>>,
    lean_types::init::system::io_error::Error,
> {
    Ok(::lean_obj::retype(
        slean_init::system::lean_std::sync::mutex::mutex_new(::lean_obj::retype(
            lean_types::Option::<HashMap<Name, EligibleDecl>>::none(),
        )),
    ))
}
