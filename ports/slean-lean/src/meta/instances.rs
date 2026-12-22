//! Port of Lean v4.37.0's `src/Lean/Meta/Instances.lean` (Copyright Microsoft Corporation,
//! Apache 2.0) on SAFETY.md's safe API: `addInstance` and `registerInstance` (every instance
//! declaration), with `computeSynthOrder`, `mkInstanceKey`, `checkNonClassInstance` and
//! `checkImpossibleInstance`. The extension itself (`addInstanceEntry`, its state readers) and
//! default instances stay compiled.

#![forbid(unsafe_code)]

use crate::core::rt::message::MessageData;
use crate::core::rt::views::*;
use crate::m;
use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::MetaResult;
use lean_obj::{LArray, Nat};
use lean_types::init::meta_types::TransparencyMode;
use lean_types::lean::expr::BinderInfo;

crate::static_name! {
    N_SEMI_OUT_PARAM = "semiOutParam";
    C_SYNTH_ORDER = "Meta.synthOrder";
}

fn nat_usize(n: &Nat) -> usize {
    n.to_u64().unwrap_or(u64::MAX) as usize
}

/// `mkInstanceKey e`.
pub fn mk_instance_key(
    m: &mut MetaM<'_>,
    e: &Expr,
) -> MetaResult<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
    let ty = m.infer_type(e.clone())?;
    m.with_new_mctx_depth(false, |m| {
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m,
            ty,
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let body = r.snd().snd().clone();
        crate::meta::discr_tree::main::mk_path(m, body, false)
    })
}

/// `computeSynthOrder.getSemiOutParamPositionsOf classTy`.
fn semi_out_param_positions(m: &mut MetaM<'_>, class_ty: &Expr) -> MetaResult<Vec<usize>> {
    let ExprView::Const {
        decl_name: class_name,
        ..
    } = class_ty.get_app_fn().view()
    else {
        return Ok(Vec::new());
    };
    let class_name = class_name.clone();
    let fty = m.infer_type(class_ty.get_app_fn().clone())?;
    m.forall_telescope_reducing(fty, false, false, |m, args, _| {
        let mut pos: Vec<usize> =
            match crate::env::class::get_out_param_positions_q(m.env(), &class_name).get() {
                Some(a) => a.iter().map(nat_usize).collect(),
                None => Vec::new(),
            };
        for (i, arg) in args.iter().enumerate() {
            let t = m.infer_type(arg.clone())?;
            if crate::data::vocab::expr::is_app_of(&t, N_SEMI_OUT_PARAM.get()) {
                pos.push(i);
            }
        }
        Ok(pos)
    })
}

/// `computeSynthOrder.assignMVarsIn e`.
fn assign_mvars_in(
    m: &mut MetaM<'_>,
    arg_mvars: &[Expr],
    arg_vars: &[Expr],
    e: &Expr,
) -> MetaResult<()> {
    let ids = crate::meta::collect_mvars::exports::get_mvars(m, e.clone())?;
    for id in ids.iter() {
        if let Some(i) = arg_mvars.iter().position(|x| x.mvar_id() == id) {
            crate::meta::imports::mvar_id_assign(m, id.clone(), arg_vars[i].clone())?;
        }
        let t = m.infer_type(Expr::mvar(id.clone()))?;
        assign_mvars_in(m, arg_mvars, arg_vars, &t)?;
    }
    Ok(())
}

/// `("" : MessageData).joinSep msgs`.
fn join_empty(msgs: Vec<MessageData>) -> MessageData {
    msgs.into_iter()
        .fold(None, |acc: Option<MessageData>, x| match acc {
            None => Some(x),
            Some(a) => Some(m!(a, "", x)),
        })
        .unwrap_or_else(|| m!(""))
}

/// `computeSynthOrder inst projInfo?`.
pub fn compute_synth_order(
    m: &mut MetaM<'_>,
    inst: &Expr,
    proj_info: Option<&lean_types::lean::proj_fns::ProjectionFunctionInfo>,
) -> MetaResult<Vec<usize>> {
    use lean_types::lean::data::options::OptionApi as _;
    m.with_transparency(TransparencyMode::Reducible, |m| {
        let inst_ty = m.infer_type(inst.clone())?;
        let r = crate::meta::meta_telescope::exports::forall_meta_telescope_reducing(
            m,
            inst_ty.clone(),
            lean_types::Option::none(),
            lean_types::lean::metavar_context::MetavarKind::from_repr(0),
        )?;
        let arg_mvars: Vec<Expr> = r.fst().iter().cloned().collect();
        let arg_bis: Vec<BinderInfo> = r.snd().fst().iter().map(|b| b.get()).collect();
        let ty = r.snd().snd().clone();
        let ty = m.whnf(ty)?;
        let inst_ty2 = inst_ty.clone();
        m.forall_telescope_reducing(inst_ty2, false, false, |m, arg_vars, _| {
            let arg_vars: Vec<Expr> = arg_vars.to_vec();
            let ty_out_params = semi_out_param_positions(m, &ty)?;
            let ty_args = ty.get_app_args();
            for (i, a) in ty_args.iter().enumerate() {
                if !ty_out_params.contains(&i) {
                    assign_mvars_in(m, &arg_mvars, &arg_vars, a)?;
                }
            }
            let check = {
                let opt = crate::lean_globals::lean::meta::instances::CHECK_SYNTH_ORDER.get();
                let opts = m.options().clone();
                crate::data::data::options::get_bool(&opts, opt.name(), opt.def_value().get())
            };
            let mut synthed: Vec<usize> = Vec::new();
            let mut to_synth: Vec<usize> = (0..arg_mvars.len())
                .filter(|&i| arg_bis[i] == BinderInfo::InstImplicit)
                .collect();
            while !to_synth.is_empty() {
                let mut next = None;
                for &i in &to_synth {
                    let t = m.infer_type(arg_mvars[i].clone())?;
                    let arg_ty = m.instantiate_mvars(t);
                    if let Some(p) = proj_info {
                        use lean_types::lean::proj_fns::ProjectionFunctionInfoApi as _;
                        if nat_usize(p.num_params()) == i {
                            assign_mvars_in(m, &arg_mvars, &arg_vars, &arg_ty)?;
                            next = Some(i);
                            break;
                        }
                    }
                    let ok =
                        m.forall_telescope_reducing(arg_ty, false, false, |m, _, arg_ty| {
                            let arg_ty = m.whnf(arg_ty)?;
                            let out = semi_out_param_positions(m, &arg_ty)?;
                            for (j, a) in arg_ty.get_app_args().iter().enumerate() {
                                use lean_types::expr_data::ExprDataApi as _;
                                if !out.contains(&j) && a.has_expr_mvar() {
                                    return Ok(false);
                                }
                            }
                            Ok(true)
                        })?;
                    if ok {
                        next = Some(i);
                        break;
                    }
                }
                let next = match next {
                    Some(n) => n,
                    None => {
                        if check {
                            let mut lines = Vec::new();
                            for &i in &to_synth {
                                let t = m.infer_type(arg_mvars[i].clone())?;
                                let t = m.instantiate_mvars(t);
                                lines.push(crate::core::rt::message::indent_expr(
                                    &crate::data::vocab::expr3::set_pp_explicit(t, true),
                                ));
                            }
                            let msg = m!(
                                "cannot find synthesization order for instance ",
                                inst.clone(),
                                " with type",
                                crate::core::rt::message::indent_expr(&inst_ty),
                                "\nall remaining arguments have metavariables:",
                                join_empty(lines)
                            );
                            return crate::meta::imports::throw_error_meta(m, msg);
                        }
                        to_synth[0]
                    }
                };
                synthed.push(next);
                to_synth.retain(|&x| x != next);
                let t = m.infer_type(arg_mvars[next].clone())?;
                assign_mvars_in(m, &arg_mvars, &arg_vars, &t)?;
                let mv = arg_mvars[next].clone();
                assign_mvars_in(m, &arg_mvars, &arg_vars, &mv)?;
            }
            if check {
                let ty2 = m.instantiate_mvars(ty.clone());
                use lean_types::expr_data::ExprDataApi as _;
                if ty2.has_expr_mvar() {
                    let msg = m!(
                        "instance does not provide concrete values for (semi-)out-params",
                        crate::core::rt::message::indent_expr(
                            &crate::data::vocab::expr3::set_pp_explicit(ty2, true)
                        )
                    );
                    return crate::meta::imports::throw_error_meta(m, msg);
                }
            }
            if crate::core::rt::trace::is_tracing_enabled_for(m.inner(), C_SYNTH_ORDER.get()) {
                let mut lines = Vec::new();
                for &i in &synthed {
                    let t = m.infer_type(arg_vars[i].clone())?;
                    lines.push(crate::core::rt::message::indent_expr(&t));
                }
                let order = crate::core::rt::message::of_list(List::from_vec(
                    synthed.iter().map(|i| m!(i.to_string())).collect(),
                ));
                let msg = m!(
                    "synthesizing the arguments of ",
                    inst.clone(),
                    " in the order ",
                    order,
                    ":",
                    join_empty(lines)
                );
                crate::core::rt::trace::add_trace(m, C_SYNTH_ORDER.get(), msg)?;
            }
            Ok(synthed)
        })
    })
}

/// `checkNonClassInstance c`.
pub fn check_non_class_instance(m: &mut MetaM<'_>, c: &Expr) -> MetaResult<()> {
    let ty = m.infer_type(c.clone())?;
    m.forall_telescope_reducing(ty, false, false, |m, _, target| {
        if m.is_class(target.clone())?.is_none() {
            let msg = m!(
                "The declaration `",
                c.clone(),
                "` should not be an instance as its return type `",
                target.clone(),
                "` is not a type class."
            );
            return crate::meta::imports::throw_error_meta(m, msg);
        }
        Ok(())
    })
}

/// `e.hasUnusedForallBindersWhere fun bi _ => !bi.isInstImplicit`.
fn has_unused_non_inst_binders(e: &Expr) -> bool {
    let mut e = e.clone();
    loop {
        let c = crate::data::vocab::expr2::cleanup_annotations(e);
        match c.view() {
            ExprView::ForallE {
                body, binder_info, ..
            } => {
                if binder_info != BinderInfo::InstImplicit
                    && !slean_leanobj::loose_bvars::has_loose_bvar_at(body, &Nat::small(0))
                {
                    return true;
                }
                e = body.clone();
            }
            ExprView::LetE { body, .. } => e = body.clone(),
            _ => return false,
        }
    }
}

fn fvar_cmp(a: &FVarId, b: &FVarId) -> std::cmp::Ordering {
    slean_rt::containers::name::quick_cmp(Name::cast_ref(a.as_obj()), Name::cast_ref(b.as_obj()))
}

/// `checkImpossibleInstance cinfo`.
pub fn check_impossible_instance(
    m: &mut MetaM<'_>,
    cinfo: &lean_types::lean::declaration::ConstantInfo,
) -> MetaResult<()> {
    use lean_types::lean::util::collect_f_vars::{State, StateApi as _};
    use slean_rt::containers::{HashSetExt as _, TreeSetExt as _};
    let ty = crate::data::vocab::declaration::ci_type(cinfo);
    if !has_unused_non_inst_binders(&ty) {
        return Ok(());
    }
    let has_sorry = crate::data::util::sorry::has_sorry(&ty);
    m.forall_telescope(ty, false, |m, args, body| {
        // `getInitialPossibleFVars.run {}`.
        let s0 = State::mk(
            lean_types::lean_std::data::hash_set::basic::HashSet::empty(),
            lean_types::lean_std::data::tree_set::basic::TreeSet::empty(),
            LArray::new(),
        );
        let mut s = crate::meta::collect_fvars::expr_collect_fvars(m, body, s0);
        for arg in args {
            let ExprView::Fvar { fvar_id } = arg.view() else { continue };
            let decl = m.get_fvar_local_decl(arg)?;
            if (crate::data::vocab::local_context::binder_info(&decl) as u8) == BinderInfo::InstImplicit as u8 {
                s = crate::data::util::collect_fvars::state_add(s, fvar_id.clone());
            }
        }
        let possible = crate::meta::collect_fvars::add_dependencies(m, s)?;
        let cmp = fvar_cmp;
        let mut msgs: Vec<MessageData> = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let ExprView::Fvar { fvar_id } = arg.view() else { continue };
            if possible.fvar_set().contains(cmp, fvar_id) {
                continue;
            }
            let Some(binder) = crate::meta::pp_binder::fvar_id_pp_as_binder(m, fvar_id)? else { continue };
            msgs.push(crate::core::rt::message::indent_d(m!("argument ", (i + 1).to_string(), ": `", binder, "`")));
        }
        if msgs.is_empty() {
            return Ok(());
        }
        let n = msgs.len();
        // `.joinSep msgs.toList .nil`.
        let joined = msgs.into_iter().fold(None, |acc: Option<MessageData>, x| match acc {
            None => Some(x),
            Some(a) => Some(m!(a, "", x)),
        });
        let joined = joined.unwrap_or_else(|| m!(""));
        let msg = m!(
            "This instance has ",
            n.to_string(),
            " argument",
            if n == 1 { "" } else { "s" },
            " that cannot be inferred using typeclass synthesis. Specifically\n",
            joined,
            "\n\nThese arguments are not instance-implicit and appear neither in another instance-implicit argument nor the return type, so they cannot be inferred using typeclass synthesis."
        );
        if has_sorry {
            crate::core::rt::log::log_warning(m, msg)?;
            Ok(())
        } else {
            crate::meta::imports::throw_error_meta(m, msg)
        }
    })
}

/// `ext.add b attrKind` in `MetaM` (src/Lean/ScopedEnvExtension.lean): `modifyEnv
/// (ext.addCore · b kind (← getCurrNamespace))`, MetaM's `modifyEnv` resetting Core's and Meta's
/// caches. `attrKind`: `global`, `local`, `scoped` (0, 1, 2).
pub fn scoped_ext_add<A: lean_obj::Value, B: lean_obj::Value, S: lean_obj::Value>(
    m: &mut MetaM<'_>,
    ext: lean_types::lean::scoped_env_extension::ScopedEnvExtension<A, B, S>,
    b: B,
    attr_kind: u8,
) {
    match attr_kind {
        0 => crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::scoped_env_extension::add_entry(ext, env, b)
        }),
        1 => crate::meta::imports::meta_modify_env(m, |env| {
            crate::env::scoped_env_extension::add_local_entry(ext, env, b)
        }),
        _ => {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            let ns = m.inner().ctx().to_cold().curr_namespace().clone();
            crate::meta::imports::meta_modify_env(m, |env| {
                crate::env::scoped_env_extension::add_scoped_entry(ext, env, ns, b)
            })
        }
    }
}

/// `instanceExtension.add entry attrKind` in `MetaM` (`modifyEnv` resets the caches).
fn instance_ext_add(
    m: &mut MetaM<'_>,
    entry: lean_types::lean::meta::instances::InstanceEntry,
    attr_kind: u8,
) {
    use lean_types::lean::scoped_env_extension::ScopedEnvExtension;
    let ext: ScopedEnvExtension<
        lean_obj::Obj,
        lean_types::lean::meta::instances::InstanceEntry,
        lean_obj::Obj,
    > = lean_obj::Value::from_obj(
        crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION
            .get()
            .clone(),
    );
    scoped_ext_add(m, ext, entry, attr_kind)
}

crate::static_name! {
    O_WARN_CLASS_DEF_REDUCIBILITY = "warn.classDefReducibility";
}

/// `addInstance declName attrKind prio`.
pub fn add_instance(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    attr_kind: u8,
    prio: &Nat,
) -> MetaResult<()> {
    {
        use lean_types::lean::declaration::ConstantInfoView;
        use lean_types::lean::meta::instances::{InstanceEntry, InstanceEntryApi as _};
        // `mkConstWithLevelParams declName`, then `getConstInfo declName`.
        let Some(cinfo) = crate::env::environment::find_meta(&m.env(), decl_name, false) else {
            return crate::meta::imports::throw_unknown_constant::<lean_obj::Obj>(
                m,
                decl_name.clone(),
            )
            .map(|_| ());
        };
        let lps: Vec<Name> = crate::data::vocab::declaration::level_params(&cinfo)
            .iter()
            .cloned()
            .collect();
        let us = lps
            .into_iter()
            .rev()
            .fold(List::nil(), |l, p| List::cons(Level::param(p), l));
        let c = Expr::r#const(decl_name.clone(), us);
        if !crate::data::util::sorry::has_sorry(&crate::data::vocab::declaration::ci_type(&cinfo)) {
            check_non_class_instance(m, &c)?;
            check_impossible_instance(m, &cinfo)?;
        }
        let keys = mk_instance_key(m, &c)?;
        let status =
            crate::env::reducibility_attrs::get_reducibility_status_core(&m.env(), &decl_name)
                as u8;
        if status == 1 {
            // `.semireducible`.
            if matches!(cinfo.view(), ConstantInfoView::DefnInfo { .. }) {
                if crate::data::data::options::get_bool(
                    m.options(),
                    O_WARN_CLASS_DEF_REDUCIBILITY.get(),
                    true,
                ) {
                    let msg = m!(
                        "Definition `",
                        crate::core::rt::message::of_name(decl_name),
                        "` of class type is semireducible. Most type class instances should be instance-reducible, so consider marking this\ndefinition with `@[instance_reducible]`. If it is intentionally semireducible, this warning can be disabled with `set_option warn.classDefReducibility false`."
                    );
                    crate::core::rt::log::log_warning(m, msg)?;
                }
            } else if crate::core::original_const_kind::was_originally_defn(
                m.env(),
                decl_name.clone(),
            ) {
                let msg = m!(
                    "instance `",
                    crate::core::rt::message::of_name(decl_name),
                    "` must be marked with `@[expose]`"
                );
                crate::core::rt::log::log_warning(m, msg)?;
            }
        }
        let proj_info = crate::core::proj_fns::get_projection_fn_info_q(m.env(), decl_name.clone());
        let synth_order = compute_synth_order(m, &c, proj_info.get())?;
        // Instance changes are tracked per class (`Instances.classChanges`), by the key's root
        // constant.
        {
            use lean_types::lean::meta::discr_tree::types::KeyView;
            if !matches!(
                keys.iter().next().map(|k| k.view()),
                Some(KeyView::Const { .. })
            ) {
                return crate::meta::imports::throw_error_meta(
                    m,
                    m!(
                        "invalid instance `",
                        crate::core::rt::message::of_name(decl_name),
                        "`, its type does not reduce to an application of a constant at reducible transparency",
                        crate::core::rt::message::indent_expr(
                            &crate::data::vocab::declaration::ci_type(&cinfo)
                        )
                    ),
                );
            }
        }
        let entry = InstanceEntry::mk(
            keys,
            c,
            prio.clone(),
            lean_types::Option::some(decl_name.clone()),
            LArray::from_vec(synth_order.into_iter().map(Nat::small).collect()),
            lean_types::lean::attributes::AttributeKind::from_repr(attr_kind),
        );
        instance_ext_add(m, entry, attr_kind);
        Ok(())
    }
}

/// `registerInstance declName attrKind prio`.
pub fn register_instance(
    m: &mut MetaM<'_>,
    decl_name: &Name,
    attr_kind: u8,
    prio: &Nat,
) -> MetaResult<()> {
    // `setReducibilityStatus declName .instanceReducible`: `modifyEnv` with `.global` and no namespace.
    let n = decl_name.clone();
    crate::meta::imports::meta_modify_env(m, |env| {
        crate::env::reducibility_attrs::set_reducibility_status_core(
            env,
            n,
            lean_types::lean::reducibility_attrs::ReducibilityStatus::from_repr(4),
            lean_types::lean::attributes::AttributeKind::from_repr(0),
            Name::anonymous(),
        )
    });
    add_instance(m, decl_name, attr_kind, prio)
}

// ---------------------------------------------------------------------------------------------
// The instance table's accessors

use lean_types::lean::meta::instances::{InstanceEntry as Entry, Instances};

use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::data::persistent_hash_set::PersistentHashSet;
use slean_rt::containers::{PersistentHashMapExt as _, PersistentHashSetExt as _};

pub(crate) fn instance_names(
    d: &Instances,
) -> &lean_types::lean::decl_keyed_map::DeclKeyedMap<Name, Entry> {
    d.instance_names()
}

/// `instanceNames.find? declName`.
pub(crate) fn find_instance_name(d: &Instances, decl_name: &Name) -> Option<Entry> {
    crate::env::decl_keyed_map::find(
        instance_names(d),
        decl_name,
        &<Entry as lean_types::derive::Inhabited>::default_value(),
    )
}

type ClassChanges =
    PersistentHashMap<Name, lean_types::List<lean_types::lean::core_m::InstanceChange>>;

fn class_changes(d: &Instances) -> ClassChanges {
    lean_obj::Value::from_obj(d.class_changes().clone())
}

/// `InstanceEntry.keyClass e`: the class an instance's key is rooted at (`addInstance` rejects
/// keys not rooted at a constant).
pub fn instance_entry_key_class(e: &Entry) -> Name {
    use lean_types::lean::meta::discr_tree::types::KeyView;
    match e.keys().iter().next().map(|k| k.view()) {
        Some(KeyView::Const { a0: c, .. }) => c.clone(),
        _ => {
            let msg = "PANIC at Lean.Meta.InstanceEntry.keyClass Lean.Meta.Instances:97:9: instance key not rooted at a constant, which `addInstance` rejects";
            lean_types::externs::init::prelude::panic_core(
                &lean_types::init::prelude::Inhabited::mk(Name::anonymous()),
                lean_obj::LString::new(msg),
            )
        }
    }
}

/// `Instances.getClassChanges d className`: the changes of the class's instances since the
/// import, newest first.
pub fn instances_get_class_changes(
    d: &Instances,
    class_name: &Name,
) -> lean_types::List<lean_types::lean::core_m::InstanceChange> {
    class_changes(d)
        .find(class_name)
        .cloned()
        .unwrap_or_else(lean_types::List::nil)
}

/// `Instances.logChange d className c` (private): `c` consed onto the class's changes.
fn instances_log_change(
    d: Instances,
    class_name: Name,
    c: lean_types::lean::core_m::InstanceChange,
) -> Instances {
    let l = lean_types::List::cons(c, instances_get_class_changes(&d, &class_name));
    let changes = class_changes(&d).insert(class_name, l);
    d.with_class_changes(lean_obj::Value::into_obj(changes))
}

/// `getInstanceClassChanges env className`: the changes of the global instances of `className`
/// (the read is recorded by type class resolution's `recordInstClassChanges`).
pub fn get_instance_class_changes(
    env: &lean_types::lean::environment::LeanEnvironment,
    class_name: &Name,
) -> lean_types::List<lean_types::lean::core_m::InstanceChange> {
    instances_get_class_changes(&instances_state(env), class_name)
}

fn erased_set(d: &Instances) -> PersistentHashSet<Name> {
    lean_obj::Value::from_obj(d.erased().clone())
}

/// `instanceExtension.getState (genRecorded := true) env`: the read is recorded by the caller's
/// own `recordExtGenAccess`, as Lean's accessors assume.
pub fn instances_state(env: &lean_types::lean::environment::LeanEnvironment) -> Instances {
    use lean_types::lean::scoped_env_extension::{ScopedEnvExtension, ScopedEnvExtensionApi as _};
    let ext = ScopedEnvExtension::<lean_obj::Obj, Entry, Instances>::cast_ref(
        crate::lean_globals::lean::meta::instances::INSTANCE_EXTENSION.get(),
    );
    let async_mode = {
        use lean_types::lean::environment::EnvExtensionApi as _;
        ext.ext().to_env_extension().async_mode().clone()
    };
    crate::env::typed::scoped_ext_get_state(
        crate::lean_globals::lean::meta::instances::INST_INHABITED_INSTANCES.get(),
        ext,
        env.clone(),
        &async_mode,
        true,
    )
}

/// `addInstanceEntry d e`: the change logged for the entry's class (`.add val priority
/// synthOrder`), then [`add_imported_instance_entry`].
pub fn add_instance_entry(d: Instances, e: Entry) -> Instances {
    let change = lean_types::lean::core_m::InstanceChange::add(
        e.val().clone(),
        e.priority().clone(),
        e.synth_order().clone(),
    );
    let d = instances_log_change(d, instance_entry_key_class(&e), change);
    add_imported_instance_entry(d, e)
}

/// `addImportedInstanceEntry d e`: an imported instance, which is no change.
///
/// As compiled code reuses the matched structure (`reset`/`reuse`), the fields move out of an
/// exclusive `d` and back, so the discrimination tree and the maps are updated in place (a shared
/// `d` is copied first, one level). Cloning a field out instead leaves it shared, and every
/// insertion then copies the root map and the path below it.
pub fn add_imported_instance_entry(d: Instances, e: Entry) -> Instances {
    {
        let mut o = d.into_obj();
        {
            let mut c = o
                .make_mut()
                .unwrap_or_else(|| unreachable!("an Instances structure"));
            let tree = lean_types::lean::meta::discr_tree::types::DiscrTree::from_obj(c.take(0));
            // `BEq InstanceEntry` is `e₁.val == e₂.val` (Expr.eqv), which compiled callers
            // specialize: a Rust equality, with no closure call per comparison and no crossing
            // through the export glue.
            let eq = |a: &lean_obj::Obj, b: &lean_obj::Obj| {
                Entry::cast_ref(a).val() == Entry::cast_ref(b).val()
            };
            let tree = crate::meta::discr_tree::basic::insert_key_value_with(
                &eq,
                tree,
                e.keys(),
                e.clone().into_obj(),
            );
            c.set(0, tree.into_obj());
            if let Some(n) = e.global_name_q().get().cloned() {
                let names = crate::env::decl_keyed_map::insert(
                    lean_types::lean::decl_keyed_map::DeclKeyedMap::<Name, Entry>::from_obj(
                        c.take(1),
                    ),
                    n.clone(),
                    e,
                );
                c.set(1, names.into_obj());
                let erased = PersistentHashSet::<Name>::from_obj(c.take(2)).erase(&n);
                c.set(2, erased.into_obj());
            }
        }
        Instances::from_obj(o)
    }
}

/// `BEq InstanceEntry`: `e₁.val == e₂.val`, the discrimination tree's value equality.
fn instance_entry_beq(a: &lean_obj::Obj, b: &lean_obj::Obj) -> bool {
    Entry::cast_ref(a).val() == Entry::cast_ref(b).val()
}

/// `InstanceModuleSummary.ofEntries env es`: the global instance entries the current module
/// exports, preprocessed for its olean (the discrimination tree's roots, the named entries the
/// module owns sorted by `ImportedDeclKeyedMap.sortOwned`, the other named entries in order).
pub fn instance_module_summary_of_entries(
    env: &lean_types::lean::environment::LeanEnvironment,
    es: &LArray<Entry>,
) -> lean_types::lean::meta::instances::InstanceModuleSummary {
    use lean_types::lean::meta::instances::{InstanceModuleSummary, InstanceModuleSummaryApi as _};
    let mut owned: Vec<(Name, Entry)> = Vec::new();
    let (mut foreign_names, mut foreign_entries) = (Vec::new(), Vec::new());
    for e in es.iter() {
        if let Some(n) = e.global_name_q().get() {
            if crate::env::decl_keyed_map::is_owned(env.clone(), n.clone()) {
                owned.push((n.clone(), e.clone()));
            } else {
                foreign_names.push(n.clone());
                foreign_entries.push(e.clone());
            }
        }
    }
    let beq = crate::meta::discr_tree::basic::ValueBeq::Rust(instance_entry_beq);
    let entries: Vec<_> = es
        .iter()
        .map(|e| (e.keys().clone(), e.clone().into_obj()))
        .collect();
    let roots = lean_obj::retype(crate::meta::discr_tree::basic::module_roots_of(
        &beq, &entries,
    ));
    let (owned_names, owned_entries) = crate::env::decl_keyed_map::sort_owned(owned);
    InstanceModuleSummary::mk(
        roots,
        lean_types::Prod::new(owned_names, owned_entries),
        lean_types::Prod::new(
            LArray::from_vec(foreign_names),
            LArray::from_vec(foreign_entries),
        ),
    )
}

/// `InstanceModuleSummary.addImported d mods`: the global entries of all imported modules (in
/// module order, with their summaries) added to the empty instance set `d`, as
/// `addImportedInstanceEntry` would: the discrimination tree from the summaries' roots, the
/// instance names' imported map from their owned and foreign entries.
pub fn instance_module_summary_add_imported(
    d: Instances,
    mods: &[Option<lean_types::lean::meta::instances::InstanceModuleSummary>],
    env: &lean_types::lean::environment::LeanEnvironment,
) -> Instances {
    use lean_types::ProdApi as _;
    use lean_types::lean::const_map::ConstMapApi as _;
    use lean_types::lean::decl_keyed_map::DeclKeyedMapApi as _;
    use lean_types::lean::environment::KernelEnvironmentApi as _;
    use lean_types::lean::meta::instances::InstanceModuleSummaryApi as _;
    let idxs: Vec<_> = mods.iter().flatten().collect();
    let beq = crate::meta::discr_tree::basic::ValueBeq::Rust(instance_entry_beq);
    let roots: Vec<_> = idxs
        .iter()
        .map(|s| lean_obj::retype(s.roots().clone()))
        .collect();
    let tree = lean_types::lean::meta::discr_tree::types::DiscrTree::<Entry>::from_obj(
        crate::meta::discr_tree::basic::of_module_roots(&beq, &roots).into_obj(),
    );
    let consts = crate::env::environment::to_kernel_env(env.clone())
        .constants()
        .map1()
        .clone();
    let owned: Vec<(LArray<Name>, LArray<Entry>)> = mods
        .iter()
        .map(|s| match s {
            Some(s) => (s.owned().fst().clone(), s.owned().snd().clone()),
            None => (LArray::new(), LArray::new()),
        })
        .collect();
    let foreign: Vec<(LArray<Name>, LArray<Entry>)> = idxs
        .iter()
        .map(|s| (s.foreign().fst().clone(), s.foreign().snd().clone()))
        .collect();
    let imported = crate::env::decl_keyed_map::of_modules(
        consts,
        &owned,
        &foreign,
        &<Entry as lean_types::derive::Inhabited>::default_value(),
    );
    let names = instance_names(&d).clone().with_imported(imported);
    d.with_discr_tree(tree).with_instance_names(names)
}

/// `Instances.eraseCore d declName`: the erasure logged for the class of the entry it had (if
/// any), then the name erased.
pub fn instances_erase_core(d: Instances, decl_name: Name) -> Instances {
    let d = match find_instance_name(&d, &decl_name) {
        Some(e) => instances_log_change(
            d,
            instance_entry_key_class(&e),
            lean_types::lean::core_m::InstanceChange::erase(decl_name.clone()),
        ),
        None => d,
    };
    let erased = erased_set(&d).insert(decl_name.clone());
    let names = crate::env::decl_keyed_map::erase(instance_names(&d).clone(), &decl_name);
    d.with_erased(lean_obj::Value::into_obj(erased))
        .with_instance_names(names)
}

/// `addDefaultInstanceEntry d e`: the priority into the (descending) priority set, and
/// `(instanceName, priority)` consed onto the class's list.
pub fn add_default_instance_entry(
    d: lean_types::lean::meta::instances::DefaultInstances,
    e: &lean_types::lean::meta::instances::DefaultInstanceEntry,
) -> lean_types::lean::meta::instances::DefaultInstances {
    use lean_types::lean::meta::instances::{
        DefaultInstanceEntryApi as _, DefaultInstancesApi as _,
    };
    use lean_types::lean_std::data::tree_map::basic::TreeMap;
    use slean_rt::containers::{TreeMapExt as _, TreeSetExt as _};
    let prio = e.priority().clone();
    let priorities = d
        .priorities()
        .clone()
        .insert(|x: &Nat, y: &Nat| y.cmp(x), prio.clone());
    let d = d.with_priorities(priorities);
    let map: TreeMap<Name, lean_types::List<lean_types::Prod<Name, Nat>>> =
        lean_obj::Value::from_obj(d.default_instances().clone());
    let entry = lean_types::Prod::new(e.instance_name().clone(), prio);
    let insts = match map.get(slean_rt::containers::name::quick_cmp, e.class_name()) {
        Some(insts) => lean_types::List::cons(entry, insts.clone()),
        None => lean_types::List::cons(entry, lean_types::List::nil()),
    };
    let map = map.insert(
        slean_rt::containers::name::quick_cmp,
        e.class_name().clone(),
        insts,
    );
    d.with_default_instances(lean_obj::Value::into_obj(map))
}

/// `isInstanceCore env declName`.
pub fn is_instance_core(
    env: &lean_types::lean::environment::LeanEnvironment,
    decl_name: &Name,
) -> bool {
    crate::env::decl_keyed_map::contains(instance_names(&instances_state(env)), decl_name)
}

/// `addDefaultInstance declName prio`: the class at the head of the declaration's type (inside
/// its telescope) gets `declName` as a default instance at `prio`; an unknown constant or a
/// non-class head throws Lean's messages.
pub fn add_default_instance(m: &mut MetaM<'_>, decl_name: &Name, prio: Nat) -> MetaResult<()> {
    let Some(info) = crate::env::environment::find_meta(&m.env(), decl_name, false) else {
        return crate::meta::imports::throw_error_meta(
            m,
            m!(
                "Unknown constant `",
                crate::data::vocab::message_format::of_const_name_port(decl_name.clone(), false),
                "`"
            ),
        );
    };
    let ty = crate::data::vocab::declaration::ci_type(&info);
    m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
        let head = crate::data::vocab::expr::get_app_fn(&ty);
        let ExprView::Const {
            decl_name: class_name,
            ..
        } = head.view()
        else {
            return crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid default instance `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`, type must be of the form `(C ...)` where `C` is a type class"
                ),
            );
        };
        let class_name = class_name.clone();
        if !crate::env::class::is_class(m.env(), &class_name) {
            return crate::meta::imports::throw_error_meta(
                m,
                m!(
                    "invalid default instance `",
                    crate::data::vocab::message_format::of_const_name_port(
                        decl_name.clone(),
                        false
                    ),
                    "`, it has type `(",
                    class_name.clone(),
                    " ...)`, but `",
                    crate::data::vocab::message_format::of_const_name_port(
                        class_name.clone(),
                        false
                    ),
                    "` is not a type class"
                ),
            );
        }
        use lean_types::lean::environment::{EnvExtensionApi as _, PersistentEnvExtensionApi as _};
        use lean_types::lean::meta::instances::DefaultInstanceEntryApi as _;
        let entry = lean_types::lean::meta::instances::DefaultInstanceEntry::mk(
            class_name,
            decl_name.clone(),
            prio,
        );
        let ext = <lean_types::lean::environment::PersistentEnvExtension<
            lean_obj::Obj,
            lean_obj::Obj,
            lean_obj::Obj,
        > as lean_obj::Value>::cast_ref(
            crate::lean_globals::lean::meta::instances::DEFAULT_INSTANCE_EXTENSION.get(),
        )
        .clone();
        let am = ext.to_env_extension().async_mode().clone();
        let env = crate::env::environment::add_entry(
            ext,
            m.env(),
            lean_obj::Value::into_obj(entry),
            &am,
            Name::anonymous(),
            lean_types::lean::environment::WriteLog::missing(),
        );
        crate::meta::imports::meta_modify_env(m, |_| env);
        Ok(())
    })
}

/// The compiled entries.
pub mod exports {

    /// `addDefaultInstance declName prio`.
    #[lean_obj::lean_export("Lean.Meta.addDefaultInstance", boxed)]
    pub fn add_default_instance(m: &mut MetaM<'_>, decl_name: Name, prio: Nat) -> MetaResult<()> {
        super::add_default_instance(m, &decl_name, prio)
    }

    #[lean_obj::lean_export("Lean.Meta.addDefaultInstanceEntry")]
    pub fn add_default_instance_entry(
        d: lean_types::lean::meta::instances::DefaultInstances,
        e: lean_types::lean::meta::instances::DefaultInstanceEntry,
    ) -> lean_types::lean::meta::instances::DefaultInstances {
        super::add_default_instance_entry(d, &e)
    }

    // The instance table's accessors.

    #[lean_obj::lean_export("Lean.Meta.InstanceModuleSummary.ofEntries")]
    pub fn instance_module_summary_of_entries(
        env: lean_types::lean::environment::LeanEnvironment,
        es: LArray<super::Entry>,
    ) -> lean_types::lean::meta::instances::InstanceModuleSummary {
        super::instance_module_summary_of_entries(&env, &es)
    }

    /// `InstanceModuleSummary.addImported d mods` (`ImportM`).
    #[lean_obj::lean_export("Lean.Meta.InstanceModuleSummary.addImported", io, boxed)]
    pub fn instance_module_summary_add_imported(
        d: super::Instances,
        mods: LArray<
            lean_types::Prod<
                lean_types::Option<lean_types::lean::meta::instances::InstanceModuleSummary>,
                LArray<lean_types::lean::scoped_env_extension::Entry<super::Entry>>,
            >,
        >,
        ctx: &lean_obj::Obj,
    ) -> Result<super::Instances, lean_types::init::system::io_error::Error> {
        use lean_types::ProdApi as _;
        // `(← read).env`: the import context's first field.
        let env = lean_types::lean::environment::LeanEnvironment::from_obj(
            ctx.ctor().expect("an ImportM context").field(0).clone(),
        );
        let mods: Vec<_> = mods.iter().map(|p| p.fst().get().cloned()).collect();
        Ok(super::instance_module_summary_add_imported(d, &mods, &env))
    }

    #[lean_obj::lean_export("Lean.Meta.addImportedInstanceEntry")]
    pub fn add_imported_instance_entry(d: super::Instances, e: super::Entry) -> super::Instances {
        super::add_imported_instance_entry(d, e)
    }
    #[lean_obj::lean_export("Lean.Meta.InstanceEntry.keyClass", boxed)]
    pub fn instance_entry_key_class(e: &super::Entry) -> Name {
        super::instance_entry_key_class(e)
    }
    #[lean_obj::lean_export("Lean.Meta.Instances.getClassChanges", boxed)]
    pub fn instances_get_class_changes(
        d: &super::Instances,
        class_name: &Name,
    ) -> lean_types::List<lean_types::lean::core_m::InstanceChange> {
        super::instances_get_class_changes(d, class_name)
    }
    #[lean_obj::lean_export("Lean.Meta.getInstanceClassChanges", boxed)]
    pub fn get_instance_class_changes(
        env: lean_types::lean::environment::LeanEnvironment,
        class_name: &Name,
    ) -> lean_types::List<lean_types::lean::core_m::InstanceChange> {
        super::get_instance_class_changes(&env, class_name)
    }
    #[lean_obj::lean_export("Lean.Meta.addInstanceEntry")]
    pub fn add_instance_entry(d: super::Instances, e: super::Entry) -> super::Instances {
        super::add_instance_entry(d, e)
    }
    #[lean_obj::lean_export("Lean.Meta.Instances.eraseCore")]
    pub fn instances_erase_core(d: super::Instances, decl_name: Name) -> super::Instances {
        super::instances_erase_core(d, decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.getGlobalInstancesIndex", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_global_instances_index(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> MetaResult<lean_types::lean::meta::discr_tree::types::DiscrTree<super::Entry>> {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::instances::InstancesApi as _;
        Ok(super::instances_state(&c.env()).discr_tree().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.getErasedInstances", boxed, red_arg(x1 borrowed, void), red_arg_boxed)]
    pub fn get_erased_instances(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
    ) -> MetaResult<lean_obj::Obj> {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::instances::InstancesApi as _;
        Ok(super::instances_state(&c.env()).erased().clone())
    }
    #[lean_obj::lean_export("Lean.Meta.isInstanceCore", boxed)]
    pub fn is_instance_core(
        env: lean_types::lean::environment::LeanEnvironment,
        decl_name: &Name,
    ) -> bool {
        super::is_instance_core(&env, decl_name)
    }
    #[lean_obj::lean_export("Lean.Meta.isInstance", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn is_instance(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: &Name,
    ) -> MetaResult<bool> {
        use crate::core::rt::core_m::CoreOps as _;
        Ok(super::is_instance_core(&c.env(), decl_name))
    }

    #[lean_obj::lean_export("Lean.Meta.getInstancePriority?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_instance_priority_q(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: &Name,
    ) -> MetaResult<lean_types::Option<Nat>> {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::instances::InstanceEntryApi as _;
        let d = super::instances_state(&c.env());
        Ok(lean_types::Option::from_option(
            super::find_instance_name(&d, decl_name).map(|e| e.priority().clone()),
        ))
    }

    #[lean_obj::lean_export("Lean.Meta.getInstanceAttrKind?", boxed, red_arg(x0 borrowed, x2 borrowed, void), red_arg_boxed)]
    pub fn get_instance_attr_kind_q(
        c: &mut crate::core::rt::core_m::CoreM<'_>,
        decl_name: &Name,
    ) -> MetaResult<
        lean_types::Option<lean_types::Boxed<lean_types::lean::attributes::AttributeKind>>,
    > {
        use crate::core::rt::core_m::CoreOps as _;
        use lean_types::lean::meta::instances::InstanceEntryApi as _;
        let d = super::instances_state(&c.env());
        Ok(lean_types::Option::from_option(
            super::find_instance_name(&d, decl_name).map(|e| lean_types::Boxed::new(e.attr_kind())),
        ))
    }

    use super::*;

    /// `Lean.Meta.computeSynthOrder` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Instances.0.Lean.Meta.computeSynthOrder", boxed)]
    pub fn compute_synth_order(
        m: &mut MetaM<'_>,
        inst: Expr,
        proj_info: lean_types::Option<lean_types::lean::proj_fns::ProjectionFunctionInfo>,
    ) -> MetaResult<LArray<Nat>> {
        let r = super::compute_synth_order(m, &inst, proj_info.get())?;
        Ok(LArray::from_vec(r.into_iter().map(Nat::small).collect()))
    }

    /// `Lean.Meta.mkInstanceKey` (private).
    #[lean_obj::lean_export("_private.Lean.Meta.Instances.0.Lean.Meta.mkInstanceKey", boxed)]
    pub fn mk_instance_key(
        m: &mut MetaM<'_>,
        e: Expr,
    ) -> MetaResult<LArray<lean_types::lean::meta::discr_tree::types::Key>> {
        super::mk_instance_key(m, &e)
    }

    /// `Lean.Meta.checkNonClassInstance`.
    #[lean_obj::lean_export("Lean.Meta.checkNonClassInstance", boxed)]
    pub fn check_non_class_instance(m: &mut MetaM<'_>, c: Expr) -> MetaResult<()> {
        super::check_non_class_instance(m, &c)
    }

    /// `Lean.Meta.checkImpossibleInstance`.
    #[lean_obj::lean_export("Lean.Meta.checkImpossibleInstance", boxed)]
    pub fn check_impossible_instance(
        m: &mut MetaM<'_>,
        cinfo: &lean_types::lean::declaration::ConstantInfo,
    ) -> MetaResult<()> {
        super::check_impossible_instance(m, cinfo)
    }

    /// `Lean.Meta.addInstance`.
    #[lean_obj::lean_export("Lean.Meta.addInstance", boxed, repr(x1 = u8))]
    pub fn add_instance(
        m: &mut MetaM<'_>,
        decl_name: Name,
        attr_kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::add_instance(m, &decl_name, attr_kind as u8, &prio)
    }

    /// `Lean.Meta.registerInstance`.
    #[lean_obj::lean_export("Lean.Meta.registerInstance", boxed, repr(x1 = u8))]
    pub fn register_instance(
        m: &mut MetaM<'_>,
        decl_name: Name,
        attr_kind: lean_types::lean::attributes::AttributeKind,
        prio: Nat,
    ) -> MetaResult<()> {
        super::register_instance(m, &decl_name, attr_kind as u8, &prio)
    }
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_meta_instbeqinstanceentry_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_instBEqInstanceEntry___lam__0___boxed" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instBEqInstanceEntry", module = "Lean.Meta.Instances")] pub c_l_lean_meta_instbeqinstanceentry "Lean.Meta.instBEqInstanceEntry" = { obj(p_l_lean_meta_instbeqinstanceentry_lam_0_boxed_0()) } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instInhabitedInstanceModuleSummary", module = "Lean.Meta.Instances")] pub c_l_lean_meta_instinhabitedinstancemodulesummary "Lean.Meta.instInhabitedInstanceModuleSummary" = {
        let x_1 = c_l_lean_meta_instinhabitedinstancemodulesummary_default();
        x_1
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.instInhabitedInstanceModuleSummary.default", module = "Lean.Meta.Instances")] pub c_l_lean_meta_instinhabitedinstancemodulesummary_default "Lean.Meta.instInhabitedInstanceModuleSummary.default" = {
        let x_1 = c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_2();
        x_1
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_0 "Lean.Meta.instInhabitedInstanceModuleSummary.default._closed_0" = {
        let x_2 = obj(lean_obj::LArray::<lean_obj::Obj>::new());
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_1 "Lean.Meta.instInhabitedInstanceModuleSummary.default._closed_1" = {
        let x_1 = c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_0();
        let x_2 = ctor(0, [x_1.clone(), x_1.clone()], 0).finish();
        x_2
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_2 "Lean.Meta.instInhabitedInstanceModuleSummary.default._closed_2" = {
        let x_1 = c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_1();
        let x_2 = c_l_lean_meta_instinhabitedinstancemodulesummary_default_closed_0();
        let x_3 = ctor(0, [x_2.clone(), x_1.clone(), x_1.clone()], 0).finish();
        x_3
    } }
}
