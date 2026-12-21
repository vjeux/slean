//! Port of Lean v4.37.0's `src/Lean/Meta/Eqns.lean` (Copyright Microsoft Corporation, Apache
//! 2.0) on SAFETY.md's safe API: the equation-lemma names (`f.eq_1`, `f.eq_def`, `f.eq_unfold`),
//! `getEqnsFor?` and `getUnfoldEqnFor?` (with `shouldGenerateEqnThms`, `alreadyGenerated?` and
//! `mkSimpleEqThm`), running the registered getters (`getEqnsFnsRef`, `getUnfoldEqnFnsRef`). The
//! environment extensions, `registerEqnThms` and the `withEqnOptions` wrapper stay Lean's
//! compiled code.

#![forbid(unsafe_code)]

use crate::core::rt::views::*;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::lean::declaration::{
    ConstantInfoView, ConstantVal, Declaration, DefinitionSafety, DefinitionVal, ReducibilityHints,
    TheoremVal,
};
use lean_types::lean::environment::ConstantKind;

type R<T> = MetaResult<T>;

const EQN_THM_SUFFIX_BASE_PREFIX: &str = "eq_";
const EQN1_THM_SUFFIX: &str = "eq_1";
const UNFOLD_THM_SUFFIX: &str = "eq_def";
const EQ_UNFOLD_THM_SUFFIX: &str = "eq_unfold";

/// `String.isNat`: decimal digits, `_` only between digits.
fn is_nat(s: &str) -> bool {
    let mut last_was_digit = false;
    for c in s.chars() {
        if c == '_' {
            if !last_was_digit {
                return false;
            }
            last_was_digit = false;
        } else if c.is_ascii_digit() {
            last_was_digit = true;
        } else {
            return false;
        }
    }
    last_was_digit
}

/// `isEqnReservedNameSuffix s`.
pub fn is_eqn_reserved_name_suffix(s: &str) -> bool {
    s.starts_with(EQN_THM_SUFFIX_BASE_PREFIX) && is_nat(&s.chars().skip(3).collect::<String>())
}

/// `isEqnLikeSuffix s`.
pub fn is_eqn_like_suffix(s: &str) -> bool {
    s == UNFOLD_THM_SUFFIX || s == EQ_UNFOLD_THM_SUFFIX || is_eqn_reserved_name_suffix(s)
}

/// `declFromEqLikeName env name`.
pub fn decl_from_eq_like_name(env: &Environment, name: &Name) -> Option<(Name, String)> {
    let NameView::Str { pre, str: s } = name.view() else {
        return None;
    };
    if !is_eqn_like_suffix(s.as_str()) {
        return None;
    }
    let s = s.as_str().to_string();
    let env_ne = crate::env::environment::set_exporting(env.clone(), false);
    for p in [
        pre.clone(),
        crate::core::private_name::private_to_user_name(pre.clone()),
    ] {
        if crate::env::environment::is_safe_definition(env_ne.clone(), p.clone())
            && !crate::meta_match::match_::matcher_info::exports::is_matcher_core(
                env.clone(),
                p.clone(),
            )
        {
            return Some((p, s));
        }
    }
    None
}

/// `mkEqLikeNameFor env declName suffix`.
pub fn mk_eq_like_name_for(env: &Environment, decl_name: &Name, suffix: &str) -> Name {
    let is_exposed = crate::env::environment::has_exposed_body(env.clone(), decl_name.clone());
    let name = Name::str(decl_name.clone(), LString::new(suffix));
    if is_exposed {
        name
    } else {
        crate::core::modifiers::mk_private_name(env, name)
    }
}

/// `shouldGenerateEqnThms declName`.
fn should_generate_eqn_thms(m: &mut MetaM<'_>, decl_name: &Name) -> R<bool> {
    let env = m.env();
    let Some(info) = crate::env::environment::find_async_q(env.clone(), decl_name.clone(), false)
        .get()
        .cloned()
    else {
        return Ok(false);
    };
    if info.kind() != ConstantKind::Defn {
        return Ok(false);
    }
    if crate::meta_match::match_::matcher_info::exports::is_matcher_core(env, decl_name.clone()) {
        return Ok(false);
    }
    let ty = info.sig().get().r#type().clone();
    Ok(!crate::meta::infer_type::is_prop(m, &ty)?)
}

/// `alreadyGenerated? declName`.
fn already_generated_q(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<Vec<Name>>> {
    let env = m.env();
    let eq1 = mk_eq_like_name_for(&env, decl_name, EQN1_THM_SUFFIX);
    if !crate::env::environment::contains(env.clone(), eq1.clone(), true) {
        return Ok(None);
    }
    let mut eqs = vec![eq1];
    let mut idx = 1usize;
    loop {
        let next = mk_eq_like_name_for(
            &env,
            decl_name,
            &format!("{EQN_THM_SUFFIX_BASE_PREFIX}{}", idx + 1),
        );
        if crate::env::environment::contains_on_branch(&env, &next) {
            eqs.push(next);
            idx += 1;
        } else {
            break;
        }
    }
    crate::meta::eqns::exports::register_eqn_thms(
        m.core_mut(),
        decl_name.clone(),
        LArray::from_vec(eqs.clone()),
    )?;
    Ok(Some(eqs))
}

/// `mkThmOrUnsafeDef thm`.
pub fn mk_thm_or_unsafe_def(env: &Environment, thm: TheoremVal) -> Declaration {
    let cval = thm.to_constant_val().clone();
    if crate::env::environment::has_unsafe(env.clone(), cval.r#type())
        || crate::env::environment::has_unsafe(env.clone(), thm.value())
    {
        Declaration::defn_decl(DefinitionVal::mk(
            cval,
            thm.value().clone(),
            ReducibilityHints::opaque(),
            DefinitionSafety::Unsafe,
            thm.all().clone(),
        ))
    } else {
        Declaration::thm_decl(thm)
    }
}

/// `mkSimpleEqThm.doRealize name info`.
fn do_realize(m: &mut MetaM<'_>, name: &Name, info: &DefinitionVal) -> R<()> {
    let cval = info.to_constant_val().clone();
    let lps = cval.level_params().clone();
    let us: Vec<Level> = lps.iter().map(|p| Level::param(p.clone())).collect();
    let us = us
        .into_iter()
        .rev()
        .fold(List::nil(), |l, u| List::cons(u, l));
    let head = Expr::r#const(cval.name().clone(), us);
    crate::meta::imports::lambda_telescope_imp(
        m,
        info.value().clone(),
        true,
        false,
        true,
        false,
        None,
        true,
        |m, xs, body| {
            let lhs = xs.iter().fold(head.clone(), |f, x| Expr::app(f, x.clone()));
            let eq = crate::meta::app_builder::mk_eq(m, lhs.clone(), body)?;
            let ty = crate::meta::imports::mk_forall_fvars(
                m,
                &LArray::from_vec(xs.to_vec()),
                eq,
                false,
                true,
                true,
                BinderInfo::Implicit,
            )?;
            let ty = crate::meta::let_to_have::let_to_have(m, &ty)?;
            let refl = crate::meta::app_builder::mk_eq_refl(m, lhs)?;
            let value = crate::meta::imports::mk_lambda_fvars(
                m,
                &LArray::from_vec(xs.to_vec()),
                refl,
                false,
                true,
                false,
                true,
                BinderInfo::Implicit,
            )?;
            let thm = TheoremVal::mk(
                ConstantVal::mk(name.clone(), lps.clone(), ty),
                value,
                List::cons(name.clone(), List::nil()),
            );
            let decl = mk_thm_or_unsafe_def(&m.env(), thm);
            crate::env::add_decl::add_decl(m.core_mut(), decl, false)?;
            crate::meta::def_eq_attrib::infer_def_eq_attr(m, name.clone())?;
            Ok(())
        },
    )
}

/// `mkSimpleEqThm declName name`.
pub fn mk_simple_eq_thm(m: &mut MetaM<'_>, decl_name: &Name, name: &Name) -> R<Option<Name>> {
    use lean_obj::closure::Closure;
    use lean_types::monad::MetaFamily;
    let Some(c) = crate::meta::imports::environment_find_q(&m.env(), decl_name) else {
        return Ok(None);
    };
    let ConstantInfoView::DefnInfo { val: info } = c.view() else {
        return Ok(None);
    };
    let info = info.clone();
    // `withEqnOptions declName (doRealize name info)`, the action `realizeConst` runs (possibly on
    // another thread): its Lean values are the closure's own captures (spec 003 FR13).
    let realize = Closure::from_monadic_fn_with::<MetaFamily>(
        vec![
            name.clone().into_obj(),
            info.into_obj(),
            decl_name.clone().into_obj(),
        ],
        0,
        |m, caps, _| {
            let act = Closure::from_monadic_fn_with::<MetaFamily>(
                vec![caps[0].clone(), caps[1].clone()],
                0,
                |m, caps, _| {
                    let n = Name::cast_ref(&caps[0]);
                    let i = lean_types::lean::declaration::DefinitionVal::cast_ref(&caps[1]);
                    match do_realize(m, n, i) {
                        Ok(()) => Ok(lean_obj::Obj::boxed(0)),
                        Err(e) => Err(e.into_obj()),
                    }
                },
            );
            let d = Name::cast_ref(&caps[2]).clone();
            match exports::with_eqn_options_e(m, d, act.into_obj()) {
                Ok(v) => Ok(v),
                Err(e) => Err(e.into_obj()),
            }
        },
    );
    crate::meta::realize::realize_const(m, decl_name.clone(), name.clone(), realize.into_obj())?;
    Ok(Some(name.clone()))
}

/// The registered getters of an `IO.Ref (List (Name → MetaM (Option α)))`, in list order.
fn registered_fns(r: &lean_obj::Obj) -> Vec<lean_obj::Obj> {
    let r: lean_types::init::system::st::Ref<lean_obj::Obj, List<lean_obj::Obj>> =
        Value::from_obj(r.clone());
    let l: List<lean_obj::Obj> = lean_types::externs::init::system::st::r_ref_get_(&r);
    l.iter().cloned().collect()
}

crate::env::environment::list_tags! {
    static EQNS_FN_TAGS = "eqns-getter-modules";
}
crate::env::environment::list_tags! {
    static UNFOLD_EQN_FN_TAGS = "unfold-eqn-getter-modules";
}

/// The tags of the getters of the reference `r` (one of the two).
fn getter_tags(r: &lean_obj::Obj) -> &'static crate::env::environment::ListTags {
    if r.ptr_eq(crate::lean_globals::lean::meta::eqns::GET_EQNS_FNS_REF.get()) {
        &EQNS_FN_TAGS
    } else {
        &UNFOLD_EQN_FN_TAGS
    }
}

/// spec 011 FR32: the getters of the reference `r` that `env`'s imports registered, newest first,
/// as a fresh process importing them holds them: each module's `registerGetEqnsFn` conses its
/// getter, and a process that imported another closure too holds that closure's getters as well.
fn visible_fns(
    env: &lean_types::lean::environment::LeanEnvironment,
    r: &lean_obj::Obj,
) -> Vec<lean_obj::Obj> {
    let mut fs = registered_fns(r);
    // in registration order (the list is newest first)
    fs.reverse();
    if let Some(order) = getter_tags(r).visible(env, fs.len()) {
        fs = order.into_iter().map(|i| fs[i].clone()).collect();
    }
    fs.reverse();
    fs
}

/// `f declName` for a registered getter `f : Name → MetaM (Option α)`.
fn call_getter(m: &mut MetaM<'_>, f: &lean_obj::Obj, decl_name: &Name) -> R<lean_obj::Obj> {
    let c = lean_obj::closure::Closure::from_obj(f.clone());
    c.call(m, vec![decl_name.clone().into_obj()])
        .map_err(lean_types::lean::exception::Exception::from_obj)
}

/// `getEqnsFor?Core declName`.
fn get_eqns_for_core(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<Vec<Name>>> {
    m.with_local_context(
        crate::core::rt::imports::local_context_empty(),
        LArray::new(),
        |m| {
            if !should_generate_eqn_thms(m, decl_name)? {
                return Ok(None);
            }
            if let Some(eqs) = already_generated_q(m, decl_name)? {
                return Ok(Some(eqs));
            }
            let env = m.env();
            for f in visible_fns(
                &env,
                crate::lean_globals::lean::meta::eqns::GET_EQNS_FNS_REF.get(),
            ) {
                let r: lean_types::Option<LArray<Name>> =
                    Value::from_obj(call_getter(m, &f, decl_name)?);
                if let Some(r) = r.get().cloned() {
                    crate::meta::eqns::exports::register_eqn_thms(
                        m.core_mut(),
                        decl_name.clone(),
                        r.clone(),
                    )?;
                    return Ok(Some(r.iter().cloned().collect()));
                }
            }
            Ok(None)
        },
    )
}

/// `withEqnOptions declName act` around a Rust action and its Lean values.
fn with_eqn_options<T: Value>(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    captures: Vec<lean_obj::Obj>,
    act: impl Fn(&mut MetaM<'_>, &[lean_obj::Obj]) -> R<T> + Send + Sync + 'static,
) -> R<T> {
    with_eqn_options_ported(m, decl_name, &|m| act(m, &captures))
}

/// `getEqnsFor? declName`.
pub fn get_eqns_for_q(m: &mut MetaM<'_>, decl_name: &Name) -> R<Option<Vec<Name>>> {
    let r: lean_types::Option<LArray<Name>> = m.with_local_context(
        crate::core::rt::imports::local_context_empty(),
        LArray::new(),
        |m| {
            with_eqn_options(
                m,
                decl_name,
                vec![decl_name.clone().into_obj()],
                |m, caps| {
                    Ok(lean_types::Option::from_option(
                        get_eqns_for_core(m, Name::cast_ref(&caps[0]))?.map(LArray::from_vec),
                    ))
                },
            )
        },
    )?;
    Ok(r.get().map(|a| a.iter().cloned().collect()))
}

/// `getUnfoldEqnFor? declName nonRec`.
pub fn get_unfold_eqn_for_q(m: &mut MetaM<'_>, decl_name: &Name, non_rec: bool) -> R<Option<Name>> {
    m.with_local_context(
        crate::core::rt::imports::local_context_empty(),
        LArray::new(),
        |m| {
            let unfold_name = mk_eq_like_name_for(&m.env(), decl_name, UNFOLD_THM_SUFFIX);
            // `withoutExporting do …`.
            let r = crate::meta::imports::without_exporting(m, |m| -> R<Option<Name>> {
                let env = m.env();
                if should_generate_eqn_thms(m, decl_name)? {
                    if crate::meta::completion_name::exports::is_recursive_definition(
                        m.core_mut(),
                        decl_name.clone(),
                    )? {
                        if crate::env::environment::contains(env.clone(), unfold_name.clone(), true)
                        {
                            return Ok(Some(unfold_name.clone()));
                        }
                        for f in visible_fns(
                            &env,
                            crate::lean_globals::lean::meta::eqns::GET_UNFOLD_EQN_FNS_REF.get(),
                        ) {
                            let r: lean_types::Option<Name> =
                                Value::from_obj(call_getter(m, &f, decl_name)?);
                            if let Some(r) = r.get().cloned() {
                                return Ok(Some(r));
                            }
                        }
                    } else if non_rec {
                        // Lean v4.38: an existing theorem must not be returned for `nonRec := false`.
                        if crate::env::environment::contains(env.clone(), unfold_name.clone(), true)
                        {
                            return Ok(Some(unfold_name.clone()));
                        }
                        let name = mk_eq_like_name_for(&m.env(), decl_name, UNFOLD_THM_SUFFIX);
                        return mk_simple_eq_thm(m, decl_name, &name);
                    }
                }
                Ok(None)
            });
            let r = r?;
            if let Some(r) = &r {
                if *r != unfold_name {
                    let msg = crate::m!(
                        "invalid unfold theorem name `",
                        crate::core::rt::message::of_name(r),
                        "` has been generated expected `",
                        crate::core::rt::message::of_name(&unfold_name),
                        "`"
                    );
                    return crate::meta::imports::throw_error_meta(m, msg);
                }
            }
            Ok(r)
        },
    )
}

// ---------------------------------------------------------------------------------------------
// The equation theorem registry (`eqnsExt`) and reserved names

use crate::core::rt::core_m::{CoreM, CoreOps as _, CoreResult};
use lean_obj::closure::Closure;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::meta::eqns::EqnsExtState;
use slean_rt::containers::PersistentHashMapExt as _;

fn eqns_ext_state(env: &Environment) -> EqnsExtState {
    let ext = crate::lean_globals::lean::meta::eqns::EQNS_EXT.get();
    crate::env::typed::env_ext_get_state_unsafe(
        crate::lean_globals::lean::meta::eqns::INST_INHABITED_EQNS_EXT_STATE.get(),
        ext,
        env.clone(),
        ext.async_mode(),
        Name::anonymous(),
        false,
    )
}

fn map_inv(st: &EqnsExtState) -> PersistentHashMap<Name, Name> {
    Value::from_obj(st.map_inv().clone())
}

/// `isEqnThm? thmName`.
pub fn is_eqn_thm_q(env: &Environment, thm_name: &Name) -> Option<Name> {
    map_inv(&eqns_ext_state(env)).find(thm_name).cloned()
}

/// `isEqnThm thmName`.
pub fn is_eqn_thm(env: &Environment, thm_name: &Name) -> bool {
    map_inv(&eqns_ext_state(env)).contains(thm_name)
}

/// `registerEqnThms declName eqThms`.
pub fn register_eqn_thms(core: &mut CoreM<'_>, decl_name: &Name, eq_thms: &[Name]) {
    // `modifyState` may apply the function on another thread: its Lean values are the closure's
    // captures (spec 003 FR13).
    let caps = vec![
        decl_name.clone().into_obj(),
        LArray::from_vec(eq_thms.to_vec()).into_obj(),
    ];
    let f = Closure::from_fn_with(caps, 1, |caps, mut args| {
        let d = Name::cast_ref(&caps[0]);
        let thms = LArray::<Name>::cast_ref(&caps[1]);
        let st = EqnsExtState::from_obj(args.remove(0));
        let mut m = map_inv(&st);
        for eq_thm in thms.iter() {
            let prev = m.find(eq_thm).cloned();
            match prev {
                Some(prev) => {
                    if prev != *d {
                        let msg = format!(
                            "PANIC at _private.Lean.Meta.Eqns.0.Lean.Meta.registerEqnThms Lean.Meta.Eqns:227:10: equation theorem `{}` is already registered for `{}`",
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                eq_thm.clone(),
                                true
                            )
                            .as_str(),
                            slean_init::core_data::init::data::to_string::name::name_to_string(
                                prev.clone(),
                                true
                            )
                            .as_str()
                        );
                        m = lean_types::externs::init::prelude::panic_core(
                            &lean_types::init::prelude::Inhabited::mk(m.clone()),
                            lean_obj::LString::new(&msg),
                        );
                    }
                }
                None => m = m.insert(eq_thm.clone(), d.clone()),
            }
        }
        EqnsExtState::mk(m.into_obj()).into_obj()
    });
    let ext = crate::lean_globals::lean::meta::eqns::EQNS_EXT
        .get()
        .clone();
    core.modify_env(|env| {
        crate::env::typed::env_ext_modify_state(
            ext.clone(),
            env,
            f.clone().into_obj(),
            ext.async_mode(),
            Name::anonymous(),
            true,
            lean_types::lean::environment::WriteLog::unlogged(),
        )
    });
}

/// `ensureReservedNameAvailable declName suffix` in `CoreM`.
fn ensure_reserved_name_available(
    core: &mut CoreM<'_>,
    decl_name: &Name,
    suffix: &str,
) -> CoreResult<()> {
    let reserved = Name::str(decl_name.clone(), lean_obj::LString::new(suffix));
    if crate::env::environment::contains(core.env().clone(), reserved.clone(), true) {
        let msg = crate::m!(
            "failed to declare `",
            crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
            "` because `",
            crate::data::vocab::message_format::of_const_name_port(reserved, true),
            "` has already been declared"
        );
        let r = core.ref_();
        let msg = crate::core::rt::trace::TraceM::add_message_context(core, msg)?;
        return Err(lean_types::lean::exception::Exception::error(r, msg));
    }
    Ok(())
}

/// `ensureEqnReservedNamesAvailable declName`.
pub fn ensure_eqn_reserved_names_available(
    core: &mut CoreM<'_>,
    decl_name: &Name,
) -> CoreResult<()> {
    ensure_reserved_name_available(core, decl_name, "eq_unfold")?;
    ensure_reserved_name_available(core, decl_name, "eq_def")?;
    ensure_reserved_name_available(core, decl_name, "eq_1")
}

crate::static_name! {
    C_ELAB_DEFINITION_EQNS = "Elab.definition.eqns";
}

/// `withOptions f x` in `MetaM` (the `CoreM` instance lifted): inside a computation recording
/// its dependencies `f` is the instance's `reportViolation` (a panic, the options unchanged).
fn with_options_meta<T>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(lean_types::lean::data::options::Options) -> lean_types::lean::data::options::Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    if lean_types::lean::core_m::ContextApi::is_recording_deps(m.inner().ctx()) {
        return crate::meta::synth_instance::with_options_unrestricted_meta(
            m,
            crate::env::globals::core_report_violation,
            k,
        );
    }
    crate::meta::synth_instance::with_options_unrestricted_meta(m, f, k)
}

/// `eqnAffectingOptions`.
fn eqn_affecting_options()
-> &'static LArray<lean_types::lean::data::options::Option<lean_types::Boxed<bool>>> {
    crate::lean_globals::lean::meta::eqns::EQN_AFFECTING_OPTIONS.get()
}

/// `withEqnOptions declName act`: `act` with the equation-affecting options reset to their
/// defaults, then set to the values stored for `declName` at definition time, if any
/// (`eqnOptionsExt.find?`, the extension's async mode, the exported level).
pub fn with_eqn_options_ported<T>(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    act: &dyn Fn(&mut MetaM<'_>) -> R<T>,
) -> R<T> {
    use lean_types::lean::env_extension::MapDeclarationExtensionApi as _;
    use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
    let ext = crate::lean_globals::lean::meta::eqns::EQN_OPTIONS_EXT.get();
    let async_mode = ext
        .to_persistent_env_extension()
        .to_env_extension()
        .async_mode()
        .clone();
    let inhabited = lean_types::init::prelude::Inhabited::mk(LArray::new());
    // v4.37's compiled `MapDeclarationExtension.find?` borrows the `Inhabited` instance.
    let values = crate::env::env_extension::map_find(
        &inhabited,
        ext,
        m.env(),
        decl_name.clone(),
        &async_mode,
        lean_types::lean::environment::OLeanLevel::from_repr(0),
    )
    .get()
    .cloned();
    let set_opts = move |os: lean_types::lean::data::options::Options| {
        use lean_types::lean::data::options::OptionApi as _;
        let inst = crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL.get();
        let mut os = eqn_affecting_options().iter().fold(os, |os, o| {
            crate::data::data::options::option_set(
                inst.clone(),
                os,
                o.clone(),
                o.def_value().clone(),
            )
        });
        if let Some(values) = values {
            for p in values.iter() {
                os = crate::data::data::options::insert(os, p.fst().clone(), p.snd().clone());
            }
        }
        os
    };
    with_options_meta(m, set_opts, act)
}

/// `saveEqnAffectingOptions declName`: the equation-affecting options whose value differs from
/// their default (read with `getOptions`), stored for `declName` in `eqnOptionsExt`, with a
/// trace, when there are any.
pub fn save_eqn_affecting_options(m: &mut MetaM<'_>, decl_name: &Name) -> R<()> {
    use lean_types::lean::data::kv_map::{DataValue, DataValueApi as _};
    use lean_types::lean::data::options::OptionApi as _;
    let opts = crate::env::core_m_ops::checked_options(m.inner().ctx());
    let inst = crate::lean_globals::lean::data::kv_map::INST_VALUE_BOOL.get();
    let mut non_defaults = Vec::new();
    for o in eqn_affecting_options().iter() {
        let v = crate::data::data::options::option_get(inst.clone(), &opts, o).get();
        if v != o.def_value().get() {
            non_defaults.push(lean_types::Prod::new(
                o.name().clone(),
                DataValue::of_bool(v),
            ));
        }
    }
    if non_defaults.is_empty() {
        return Ok(());
    }
    if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_ELAB_DEFINITION_EQNS.get()) {
        let msg = crate::m!("saving equation-affecting options for ", decl_name.clone());
        crate::core::rt::trace::add_trace(m, C_ELAB_DEFINITION_EQNS.get(), msg)?;
    }
    let ext = crate::lean_globals::lean::meta::eqns::EQN_OPTIONS_EXT
        .get()
        .clone();
    let name = decl_name.clone();
    let values = LArray::from_vec(non_defaults);
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::typed::map_ext_insert(ext, env, name, values, false)
    });
    Ok(())
}

/// The compiled entries.
pub mod exports {

    /// `withEqnOptions declName act` with `act` a Lean action.
    #[lean_obj::lean_export("Lean.Meta.withEqnOptions", erased = [0], boxed, red_arg(x1, x2, x3 borrowed, x4 borrowed, x5 borrowed, x6 borrowed, void), red_arg_boxed)]
    pub fn with_eqn_options_e(
        m: &mut MetaM<'_>,
        decl_name: Name,
        act: lean_obj::Obj,
    ) -> R<lean_obj::Obj> {
        super::with_eqn_options_ported(m, &decl_name, &|m| {
            <lean_obj::closure::Closure as lean_obj::Value>::cast_ref(&act)
                .call(m, Vec::new())
                .map_err(lean_types::lean::exception::Exception::from_obj)
        })
    }
    /// `saveEqnAffectingOptions declName`.
    #[lean_obj::lean_export("Lean.Meta.saveEqnAffectingOptions", boxed)]
    pub fn save_eqn_affecting_options(m: &mut MetaM<'_>, decl_name: Name) -> R<()> {
        super::save_eqn_affecting_options(m, &decl_name)
    }

    /// `registerGetEqnsFn f`: only while initializing (`Lean.initializing`: `IO.initializing` or
    /// the importing flag), `f` consed onto the getters' reference; Lean's user error otherwise.
    #[lean_obj::lean_export("Lean.Meta.registerGetEqnsFn", io, boxed)]
    pub fn register_get_eqns_fn(
        f: lean_obj::Obj,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        register_getter(
            crate::lean_globals::lean::meta::eqns::GET_EQNS_FNS_REF.get(),
            f,
        )
    }
    /// `registerGetUnfoldEqnFn f`: as `registerGetEqnsFn`, for the unfold-theorem getters.
    #[lean_obj::lean_export("Lean.Meta.registerGetUnfoldEqnFn", io, boxed)]
    pub fn register_get_unfold_eqn_fn(
        f: lean_obj::Obj,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        register_getter(
            crate::lean_globals::lean::meta::eqns::GET_UNFOLD_EQN_FNS_REF.get(),
            f,
        )
    }
    fn register_getter(
        r: &lean_obj::Obj,
        f: lean_obj::Obj,
    ) -> Result<(), lean_types::init::system::io_error::Error> {
        if !crate::data::util::importing_flag::initializing() {
            return Err(slean_init::system::init::system::io_error::user_error(
                lean_obj::LString::new(
                    "failed to register equation getter, this kind of extension can only be registered during initialization",
                ),
            ));
        }
        let r: lean_types::init::system::st::Ref<lean_obj::Obj, lean_types::List<lean_obj::Obj>> =
            lean_types::init::system::st::Ref::cast_ref(r).clone();
        // `ref.modify (f :: ·)` is `Ref.modifyUnsafe`: take, then put (`lean_st_ref_put`). A swap
        // after the take would spin on a multi-threaded ref, whose taken cell holds no value.
        let fs = lean_types::externs::init::system::st::r_ref_take(&r);
        // spec 011 FR32: the getter's module, its registration being the list's `len`th
        super::getter_tags(r.as_obj()).note(fs.iter().count());
        let _ =
            lean_types::externs::init::system::st::r_ref_put_(&r, lean_types::List::cons(f, fs));
        Ok(())
    }

    #[lean_obj::lean_export("Lean.Meta.isEqnThm?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_eqn_thm_q(
        m: &mut CoreM<'_>,
        thm_name: &Name,
    ) -> CoreResult<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::is_eqn_thm_q(
            &m.env(),
            thm_name,
        )))
    }
    #[lean_obj::lean_export("Lean.Meta.isEqnThm", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_eqn_thm(m: &mut CoreM<'_>, thm_name: &Name) -> CoreResult<bool> {
        Ok(super::is_eqn_thm(&m.env(), thm_name))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Eqns.0.Lean.Meta.registerEqnThms", boxed, red_arg(x0, x1, x3 borrowed, void), red_arg_boxed)]
    pub fn register_eqn_thms(
        m: &mut CoreM<'_>,
        decl_name: Name,
        eq_thms: LArray<Name>,
    ) -> CoreResult<()> {
        let v: Vec<Name> = eq_thms.iter().cloned().collect();
        super::register_eqn_thms(m, &decl_name, &v);
        Ok(())
    }
    #[lean_obj::lean_export("Lean.Meta.ensureEqnReservedNamesAvailable", boxed)]
    pub fn ensure_eqn_reserved_names_available(
        m: &mut CoreM<'_>,
        decl_name: Name,
    ) -> CoreResult<()> {
        super::ensure_eqn_reserved_names_available(m, &decl_name)
    }
    use super::*;
    use lean_types::Prod;

    #[lean_obj::lean_export("Lean.Meta.isEqnReservedNameSuffix", boxed)]
    pub fn is_eqn_reserved_name_suffix(s: LString) -> bool {
        super::is_eqn_reserved_name_suffix(s.as_str())
    }
    #[lean_obj::lean_export("Lean.Meta.isEqnLikeSuffix", boxed)]
    pub fn is_eqn_like_suffix(s: LString) -> bool {
        super::is_eqn_like_suffix(s.as_str())
    }
    #[lean_obj::lean_export("Lean.Meta.declFromEqLikeName")]
    pub fn decl_from_eq_like_name(
        env: Environment,
        name: Name,
    ) -> lean_types::Option<Prod<Name, LString>> {
        lean_types::Option::from_option(
            super::decl_from_eq_like_name(&env, &name).map(|(p, s)| Prod::new(p, LString::new(&s))),
        )
    }
    #[lean_obj::lean_export("Lean.Meta.mkEqLikeNameFor")]
    pub fn mk_eq_like_name_for(env: Environment, decl_name: Name, suffix: LString) -> Name {
        super::mk_eq_like_name_for(&env, &decl_name, suffix.as_str())
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Eqns.0.Lean.Meta.shouldGenerateEqnThms", boxed)]
    pub fn should_generate_eqn_thms(m: &mut MetaM<'_>, decl_name: Name) -> R<bool> {
        super::should_generate_eqn_thms(m, &decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.alreadyGenerated?", boxed, red_arg(x0, x4 borrowed, void), red_arg_boxed)]
    pub fn already_generated_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> R<lean_types::Option<LArray<Name>>> {
        Ok(lean_types::Option::from_option(
            super::already_generated_q(m, &decl_name)?.map(LArray::from_vec),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.mkSimpleEqThm", boxed)]
    pub fn mk_simple_eq_thm(
        m: &mut MetaM<'_>,
        decl_name: Name,
        name: Name,
    ) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(super::mk_simple_eq_thm(
            m, &decl_name, &name,
        )?))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Eqns.0.Lean.Meta.getEqnsFor?Core", boxed)]
    pub fn get_eqns_for_q_core(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> R<lean_types::Option<LArray<Name>>> {
        Ok(lean_types::Option::from_option(
            super::get_eqns_for_core(m, &decl_name)?.map(LArray::from_vec),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getEqnsFor?", boxed)]
    pub fn get_eqns_for_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
    ) -> R<lean_types::Option<LArray<Name>>> {
        Ok(lean_types::Option::from_option(
            super::get_eqns_for_q(m, &decl_name)?.map(LArray::from_vec),
        ))
    }
    #[lean_obj::lean_export("Lean.Meta.getUnfoldEqnFor?", boxed)]
    pub fn get_unfold_eqn_for_q(
        m: &mut MetaM<'_>,
        decl_name: Name,
        non_rec: bool,
    ) -> R<lean_types::Option<Name>> {
        Ok(lean_types::Option::from_option(
            super::get_unfold_eqn_for_q(m, &decl_name, non_rec)?,
        ))
    }
}

#[allow(dead_code)]
fn _nat(_: Nat) {}
