//! Port of `Lean.Server.Completion.EligibleHeaderDecls`
//! (`src/Lean/Server/Completion/EligibleHeaderDecls.lean`): the declarations completion may
//! offer, the header's cached once. The cache is a `builtin_initialize` mutex
//! (compiler-ir's); `forEligibleDeclsM` is plain Rust over the caller's dictionaries.

use crate::meta::basic::MetaOps;
use crate::server::server::file_worker::utils::atomically;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Nat, Obj, Shared, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::data::lsp::language_features::{CompletionItemKind, CompletionItemTag};
use lean_types::lean::declaration::{ConstantInfo, ConstantInfoView};
use lean_types::lean::environment::LeanEnvironment;
use lean_types::lean::exception::Exception;
use lean_types::lean::server::completion::eligible_header_decls::EligibleDecl;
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
#[lean_obj::lean_export("Lean.Server.Completion.getCompletionKindForDecl", boxed, ret_repr = u8)]
pub fn get_completion_kind_for_decl(
    m: &mut MetaM<'_>,
    const_info: &ConstantInfo,
) -> Result<CompletionItemKind, Exception> {
    let env = m.env();
    let name = crate::data::vocab::declaration::ci_name(const_info);
    if crate::data::vocab::declaration::is_ctor(const_info) {
        Ok(CompletionItemKind::Constructor)
    } else if crate::data::vocab::declaration::is_inductive(const_info) {
        if crate::env::class::is_class(env, &name) {
            Ok(CompletionItemKind::Class)
        } else if is_enum_type(m, &name)? {
            Ok(CompletionItemKind::Enum)
        } else {
            Ok(CompletionItemKind::Struct)
        }
    } else if crate::core::original_const_kind::was_originally_theorem(env.clone(), name.clone()) {
        Ok(CompletionItemKind::Event)
    } else if is_projection_fn(env, &name) {
        Ok(CompletionItemKind::Field)
    } else {
        // `withTheReader Core.Context ({ · with maxHeartbeats := 0 })`.
        let core_ctx = m.inner().ctx().clone();
        let cold = core_ctx
            .to_cold()
            .clone()
            .with_max_heartbeats(Nat::small(0));
        let core_ctx = core_ctx.with_to_cold(cold);
        let ty = crate::data::vocab::declaration::ci_type(const_info);
        let is_function = {
            let mut m2 = m.map_inner(|core| core.rebind(&core_ctx));
            let t = m2.whnf(ty)?;
            matches!(t.view(), lean_types::lean::expr::ExprView::ForallE { .. })
        };
        if is_function {
            Ok(CompletionItemKind::Function)
        } else {
            Ok(CompletionItemKind::Constant)
        }
    }
}

/// `Lean.Server.Completion.getCompletionTagsForDecl declName` (MetaM).
#[lean_obj::lean_export("Lean.Server.Completion.getCompletionTagsForDecl", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
pub fn get_completion_tags_for_decl(
    m: &mut MetaM<'_>,
    decl_name: Name,
) -> Result<LArray<CompletionItemTag>, Exception> {
    if crate::elab::linter::deprecated::entries::is_deprecated(m.env(), decl_name) {
        Ok(LArray::from_vec(vec![CompletionItemTag::deprecated()]))
    } else {
        Ok(LArray::new())
    }
}

/// `pure x` in `MetaM`.
fn pure_meta(x: Obj) -> Obj {
    let x = Shared::new(x);
    Closure::from_monadic_fn::<lean_types::monad::MetaFamily>(0, move |_, _| Ok(x.get().clone()))
        .into_obj()
}

/// `Lean.Server.Completion.getEligibleHeaderDecls env` (MetaM): the header's declarations
/// completion may offer, computed once.
#[lean_obj::lean_export("Lean.Server.Completion.getEligibleHeaderDecls", boxed)]
pub fn get_eligible_header_decls(
    m: &mut MetaM<'_>,
    env: LeanEnvironment,
) -> Result<EligibleHeaderDecls, Exception> {
    let mutex = crate::lean_globals::lean::server::completion::eligible_header_decls::ELIGIBLE_HEADER_DECLS_MUTEX.get();
    atomically(mutex, |r| {
        if let Some(cached) = r.get().get() {
            return Ok(cached.clone());
        }
        let mut eligible = EligibleHeaderDecls::empty();
        // `map₁` holds the header's declarations.
        let constants = crate::env::environment::constants(env.clone());
        // v4.37's `map₁` is the imported constants' tries (`ImportedConsts.foldl`).
        let entries: Vec<(Name, ConstantInfo)> = slean_rt::containers::const_trie::fold(
            lean_obj::Value::as_obj(constants.map1()),
            Vec::new(),
            |mut acc, k, v| {
                acc.push((k.clone(), ConstantInfo::cast_ref(v).clone()));
                acc
            },
        );
        for (decl_name, c) in entries {
            if crate::meta::completion_name::exports::allow_completion(
                env.clone(),
                decl_name.clone(),
            ) {
                let kind = get_completion_kind_for_decl(m, &c)?;
                let tags = get_completion_tags_for_decl(m, decl_name.clone())?;
                eligible = eligible.insert(
                    decl_name,
                    EligibleDecl::mk(
                        c,
                        pure_meta(Boxed::new(kind).into_obj()),
                        pure_meta(tags.into_obj()),
                    ),
                );
            }
        }
        r.set(LOption::some(eligible.clone()));
        Ok(eligible)
    })
}

/// `Lean.Server.Completion.allowCompletion eligibleHeaderDecls env declName`.
#[lean_obj::lean_export("Lean.Server.Completion.allowCompletion", boxed)]
pub fn allow_completion(
    eligible_header_decls: &EligibleHeaderDecls,
    env: LeanEnvironment,
    decl_name: Name,
) -> bool {
    eligible_header_decls.contains(&decl_name)
        || (lean_types::lean::data::persistent_hash_map::PersistentHashMap::<Name, ConstantInfo>::cast_ref(
            crate::env::environment::constants(env.clone()).map2(),
        )
        .contains(&decl_name)
            && crate::meta::completion_name::exports::allow_completion(env, decl_name))
}

/// `getEligibleHeaderDecls env`, a `MetaM` action.
fn get_eligible_header_decls_action(env: Obj) -> Closure {
    let env = lean_obj::Shared::new(env);
    crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        get_eligible_header_decls(m, LeanEnvironment::from_obj(env.get().clone()))
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
}

/// `getCompletionKindForDecl c`, a `MetaM` action.
fn get_completion_kind_for_decl_action(c: Obj) -> Closure {
    let c = lean_obj::Shared::new(c);
    crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        get_completion_kind_for_decl(m, ConstantInfo::cast_ref(c.get()))
            .map(|k| Obj::boxed(k as u8 as usize))
            .map_err(Value::into_obj)
    })
}

/// `getCompletionTagsForDecl n`, a `MetaM` action.
fn get_completion_tags_for_decl_action(n: Obj) -> Closure {
    let n = lean_obj::Shared::new(n);
    crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(0, move |m, _| {
        get_completion_tags_for_decl(m, Name::from_obj(n.get().clone()))
            .map(Value::into_obj)
            .map_err(Value::into_obj)
    })
}

/// `Lean.Server.Completion.forEligibleDeclsM f` (monad-generic, over the caller's dictionaries):
/// `f` on the header's eligible declarations (the cached map's order), then on the current
/// file's declarations completion allows, whose kind and tags are computed lazily (`MetaM`
/// actions).
#[lean_obj::lean_export("Lean.Server.Completion.forEligibleDeclsM", erased = [0], red_arg(x1, x2, x3, x4))]
pub fn for_eligible_decls_m(
    inst_monad: lean_types::init::prelude::Monad<Obj>,
    inst_env: lean_types::lean::environment::MonadEnv<Obj>,
    inst_lift: lean_types::init::prelude::MonadLiftT<Obj, Obj>,
    f: Obj,
) -> Obj {
    use lean_types::lean::environment::MonadEnvApi as _;
    let d = crate::data::monad::Dict::new(&inst_monad);
    // Each continuation's Lean values (the instances, `f`, the environment) are its captures
    // (spec 003 FR13).
    let caps = vec![d.inst(), inst_lift.into_obj(), f];
    d.bind_with(inst_env.get_env().clone(), caps, |c, env| {
        let d = crate::data::monad::Dict::of(&c[0]);
        let lifted = Closure::cast_ref(&c[1]).apply2(
            Obj::boxed(0),
            get_eligible_header_decls_action(env.clone()).into_obj(),
        );
        d.bind_with(lifted, vec![c[0].clone(), c[2].clone(), env], |c, decls| {
            let d = crate::data::monad::Dict::of(&c[0]);
            let beq = slean_init::lean_globals::init::prelude::INST_B_EQ
                .get()
                .clone();
            let hash = slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                .get()
                .clone();
            let header = slean_init::core_data::lean_std::data::hash_map::basic::hash_map_for_m(
                ::lean_obj::retype_ref(&beq),
                ::lean_obj::retype_ref(&hash),
                Value::from_obj(c[0].clone()),
                c[1].clone(),
                ::lean_obj::retype(EligibleHeaderDecls::from_obj(decls)),
            );
            d.bind_with(header, c.to_vec(), |c, _| {
                // `map₂` holds the current file's declarations. The action, environment and
                // monad instance are the closure's captures (spec 003 FR13).
                let kaps = vec![c[1].clone(), c[2].clone(), c[0].clone()];
                let g = Closure::from_fn_with(kaps, 2, |kaps, a| {
                    let (name, c) = (Name::from_obj(a[0].clone()), a[1].clone());
                    if crate::meta::completion_name::exports::allow_completion(
                        LeanEnvironment::from_obj(kaps[1].clone()),
                        name.clone(),
                    ) {
                        let decl = EligibleDecl::mk(
                            ConstantInfo::from_obj(c.clone()),
                            get_completion_kind_for_decl_action(c).into_obj(),
                            get_completion_tags_for_decl_action(name.clone().into_obj()).into_obj(),
                        );
                        Closure::from_obj(kaps[0].clone()).apply2(name.into_obj(), decl.into_obj())
                    } else {
                        crate::data::monad::Dict::new(
                            lean_types::init::prelude::Monad::<Obj>::cast_ref(&kaps[2]),
                        )
                        .pure(Obj::boxed(0))
                    }
                });
                let constants =
                    crate::env::environment::constants(LeanEnvironment::from_obj(c[2].clone()));
                crate::data::data::persistent_hash_map::for_m(
                    Value::from_obj(c[0].clone()),
                    ::lean_obj::retype_ref(
                        &slean_init::lean_globals::init::prelude::INST_B_EQ
                            .get()
                            .clone(),
                    ),
                    ::lean_obj::retype_ref(
                        &slean_init::lean_globals::init::prelude::INST_HASHABLE_NAME
                            .get()
                            .clone(),
                    ),
                    Value::from_obj(constants.map2().clone()),
                    g.into_obj(),
                )
            })
        })
    })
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
