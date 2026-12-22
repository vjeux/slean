//! Port of `src/Lean/Meta/SynthInstance.lean` (Lean v4.37.0, Leonardo de Moura and Daniel
//! Selsam, Apache 2.0) on SAFETY.md's safe API: type class resolution by tabled resolution. The
//! generator stack, the resume stack and the table of goals are plain Rust (they never reach
//! Lean code); the algorithm, its order, its messages and its traces are Lean's. Calls into
//! compiled Lean go through [`crate::meta::imports`] (IR's generated `import!` glue); no `unsafe`.

#![forbid(unsafe_code)]

use crate::meta::basic::{MetaM, MetaOps};
use crate::meta::imports::{self as lean, MetaResult};
use lean_obj::except::catch_internal_id;

use crate::core::rt::message;
use crate::core::rt::trace::{option_trace_result, with_trace_node};
use crate::meta::basic::{LocalDeclExt, expr_array};
use crate::meta::imports::{AbstractMVarsResult, PreprocessKind};
#[allow(unused_imports)]
use lean_obj::except::{LeanException, try_catch, try_catch_runtime};
use lean_types::lean::meta::basic::SynthInstanceCacheKey;

use lean_types::lean::meta::basic::SynthInstanceCacheEntry;
use lean_types::lean::meta::synth_instance::SynthNormContext;

use crate::core::rt::core_m::{CoreM, CoreOps};
use crate::core::rt::imports as core_lean;
use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::trace::{TraceM, add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::env::core_m_ops::get_recorded_option_nat;
use crate::m;

crate::static_name! {
    C_SYNTH = "Meta.synthInstance";
    C_INSTANCES = "Meta.synthInstance.instances";
    C_CACHE = "Meta.synthInstance.cache";
    C_SYNTH_PENDING = "Meta.synthPending";
}

/// `SynthInstance.getMaxHeartbeats opts`: `synthInstance.maxHeartbeats.get opts * 1000`.
pub fn get_max_heartbeats(opts: &Options) -> Nat {
    let v = crate::core::rt::options::nat_of(opts, lean::synth_instance_max_heartbeats_option());
    v.mul(&Nat::small(1000))
}

/// `throwError msg` in `MetaM`.
pub fn throw_error<T>(m: &mut MetaM<'_>, msg: MessageData) -> MetaResult<T> {
    let r = m.inner().ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

/// `trace[cls] msg`, `msg` built only when the class is enabled.
fn trace_m(
    m: &mut MetaM<'_>,
    cls: &Name,
    msg: impl FnOnce(&mut MetaM<'_>) -> MessageData,
) -> MetaResult<()> {
    if is_tracing_enabled_for(m.inner(), cls) {
        let msg = msg(m);
        add_trace(m, cls, msg)?;
    }
    Ok(())
}

/// `mvarId.assign val`.
fn assign(m: &mut MetaM<'_>, id: MVarId, val: Expr) {
    m.modify_mctx(|mctx| lean::metavar_context_assign(mctx, id, val));
}

/// `mvarId.isAssigned`.
fn is_assigned(m: &MetaM<'_>, id: &MVarId) -> bool {
    m.with_mctx_ref(|mctx| crate::meta::meta_basic::mctx_expr_assignment(mctx, id).is_some())
}

/// `Instance`: a candidate and the order of its instance-implicit arguments. With `fresh_levels`,
/// `val` is a constant whose universe levels are replaced with fresh universe metavariables when it
/// is used (`Instance.getVal`): goals such as `DFunLike ?F ?α ?β` match thousands of instances, of
/// which resolution usually tries a few.
#[derive(Clone)]
pub struct Instance {
    pub val: Expr,
    pub synth_order: LArray<Nat>,
    pub fresh_levels: bool,
}

impl Instance {
    /// `Instance.getVal inst`: `val`, its universe levels instantiated with fresh metavariables if
    /// needed.
    pub fn get_val(&self, m: &mut MetaM<'_>) -> MetaResult<Expr> {
        if self.fresh_levels
            && let ExprView::Const { us, .. } = self.val.view()
        {
            let mut ls = Vec::new();
            for _ in us.iter() {
                ls.push(m.mk_fresh_level_mvar()?);
            }
            return Ok(self.val.update_const(List::from_vec(ls)));
        }
        Ok(self.val.clone())
    }
}

// ---------------------------------------------------------------------------------------------
// Instances and goals.

/// `getInstancesLazy type`: the global and local instances that may unify with `type`, in the
/// order they are tried last first; the global instances' universe levels not instantiated
/// (`Instance.freshLevels`). The class's local instances and the changes of its global instances
/// are recorded (`RecordedDeps.localInstClasses`, `RecordedDeps.instClassChanges`).
pub fn get_instances_lazy(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Vec<Instance>> {
    let local_instances = m.local_instances().clone();
    m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
        let Some(class_name) = m.is_class(ty.clone())? else {
            return throw_error(m, m!("type class instance expected", indent_expr(&ty)));
        };
        crate::env::core_m_ops::record_local_inst_class(m.inner_mut(), class_name.clone())?;
        let changes = crate::meta::instances::get_instance_class_changes(&m.env(), &class_name);
        crate::env::core_m_ops::record_inst_class_changes(
            m.inner_mut(),
            class_name.clone(),
            changes,
        )?;
        let globals = lean::get_global_instances_index(m.inner_mut())?;
        let mut entries: Vec<lean::InstanceEntry> =
            crate::meta::discr_tree::main::get_unify_vec(m, &globals, ty.clone())?;
        // `insertionSort fun e₁ e₂ => e₁.priority < e₂.priority`: stable.
        for i in 1..entries.len() {
            let mut j = i;
            while j > 0 && entries[j].priority() < entries[j - 1].priority() {
                entries.swap(j, j - 1);
                j -= 1;
            }
        }
        let erased = lean::get_erased_instances(m.inner_mut())?;
        let env = m.env();
        let exporting = env.is_exporting();
        let mut out = Vec::new();
        for e in &entries {
            let val = e.val();
            match val.view() {
                ExprView::Const { decl_name, us } => {
                    if lean::name_set_contains(&erased, decl_name) {
                        continue;
                    }
                    if exporting && !lean::environment_contains(&env, decl_name, true) {
                        continue;
                    }
                    out.push(Instance {
                        val: val.clone(),
                        synth_order: e.synth_order().clone(),
                        fresh_levels: us.iter().next().is_some(),
                    });
                }
                _ => panic!("global instance is not a constant"),
            }
        }
        for linst in local_instances.iter() {
            if linst.class_name() == &class_name {
                let fvar = linst.fvar().clone();
                let fvar_ty = m.infer_type(fvar.clone())?;
                let synth_order =
                    m.forall_telescope_reducing(fvar_ty, false, false, |m, xs, _| {
                        let mut order = LArray::new();
                        for (i, x) in xs.iter().enumerate() {
                            if m.get_fvar_local_decl(x)?.binder_info() == BinderInfo::InstImplicit {
                                order = order.push(Nat::small(i));
                            }
                        }
                        Ok(order)
                    })?;
                out.push(Instance {
                    val: fvar,
                    synth_order,
                    fresh_levels: false,
                });
            }
        }
        let cls = C_INSTANCES.get();
        trace_m(m, cls, |_| {
            let vals: Vec<Expr> = out.iter().map(|i| i.val.clone()).collect();
            message::of_array_expr(&expr_array(&vals))
        })?;
        Ok(out)
    })
}

/// `getInstances type`: [`get_instances_lazy`] with each instance's universe levels instantiated.
pub fn get_instances(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Vec<Instance>> {
    let mut out = Vec::new();
    for inst in get_instances_lazy(m, ty)? {
        out.push(Instance {
            val: inst.get_val(m)?,
            synth_order: inst.synth_order,
            fresh_levels: false,
        });
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// The entry points: `synthInstanceCore?` (preprocessing, the cache with its recorded
// dependencies, the search) and its wrappers. The cache helpers run Lean's compiled code.

/// The raw lookup of `getRecordedOption` (Lean/CoreM.lean), with its `recordOptionAccess`.
pub(crate) fn get_recorded_option_raw(
    c: &mut CoreM<'_>,
    name: &Name,
) -> MetaResult<lean_types::Option<DataValue>> {
    let raw = core_lean::options_find(c.options(), name);
    lean::record_option_access(c, name.clone(), &raw)?;
    Ok(raw)
}

/// `toMessageData (o : Option Expr)`: `<not-available>` for `none`.
fn opt_expr_message(o: &Option<Expr>) -> MessageData {
    match o {
        None => message::of_str("<not-available>"),
        Some(e) => message::of_expr(e),
    }
}

/// `synthInstanceCore? type maxResultSize?`.
pub fn synth_instance_core(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Option<Expr>> {
    let max_result_size = match max_result_size {
        Some(n) => n,
        None => get_recorded_option_nat(m.inner_mut(), lean::synth_instance_max_size_option())?,
    };

    {
        let parent_recording = m.inner().ctx().is_recording_deps();
        let base = m.options().clone();
        let env = m.env();
        let mut parent_deps = None;
        m.inner_mut().state().update(|s| {
            parent_deps = Some(s.recorded_deps().clone());
            let deps = lean_types::lean::core_m::RecordedDeps::mk(
                LArray::new(),
                base.clone(),
                LArray::new(),
                lean::environment_tracked_gen(&env),
                env.decl_change_log().size().clone(),
                env.const_gen().clone(),
                LArray::new(),
                LArray::new(),
            );
            let env2 = lean::environment_set_recording_deps(
                lean::environment_mark_recording_start(env.clone()),
                true,
            );
            s.with_recorded_deps(deps).with_env(env2)
        });
        let parent_deps = parent_deps.expect("set by the update");
        let r = synth_instance_core_body(m, &ty, max_result_size, parent_recording);
        // `finally`.
        m.inner_mut().state().update(|s| {
            let env = lean::environment_set_recording_deps(s.env().clone(), parent_recording);
            let deps = if parent_recording {
                cache::merge_into(s.recorded_deps(), parent_deps.clone())
            } else {
                parent_deps.clone()
            };
            s.with_env(env).with_recorded_deps(deps)
        });
        r
    }
}

fn synth_instance_core_body(
    m: &mut MetaM<'_>,
    ty: &Expr,
    max_result_size: Nat,
    parent_recording: bool,
) -> MetaResult<Option<Expr>> {
    let cctx = crate::core::rt::core_m::copy_of(m.inner().ctx());
    let cctx = cctx.with_is_recording_deps(true);
    m.with_inner(
        |c| c.rebind(&cctx),
        |m| {
            with_trace_node(
                m,
                C_SYNTH.get(),
                option_trace_result,
                |m, _| Ok(m!(m.instantiate_mvars(ty.clone()))),
                |m| {
                    let keyed = lean::config_to_config_with_key(query_config(m));
                    let ctx = crate::core::rt::core_m::copy_of(m.ctx())
                        .with_keyed_config(keyed)
                        .with_in_type_class_resolution(true);
                    m.with_meta_ctx(&ctx, |m| {
                        synth_instance_search(
                            m,
                            ty.clone(),
                            max_result_size.clone(),
                            parent_recording,
                        )
                    })
                },
                true,
                "",
            )
        },
    )
}

/// The raw cache key components a resolution `synthPending` starts in `m`'s context fixes (the local
/// instances, option flags, tracing and exporting; its type, depth and maximum size are its own):
/// the native engine's nested resolutions' keys in Meta's cache.
pub(crate) fn nested_key_template(m: &MetaM<'_>) -> SynthInstanceCacheKey {
    SynthInstanceCacheKey::mk(
        m.local_instances().clone(),
        Expr::bvar(Nat::small(0)),
        m.ctx().synth_pending_depth().clone(),
        Nat::small(0),
        m.inner().ctx().option_flags(),
        is_tracing_enabled_for(m.inner(), C_SYNTH.get()),
        m.env().is_exporting(),
        LArray::new(),
    )
}

/// The `Meta.Config` a type class resolution query runs under. From v4.36, `synthInstanceConfig`,
/// which replaces the ambient configuration. Up to v4.35, `synthInstanceCore?` overrode six of the
/// ambient configuration's fields (`withConfig fun config => { config with isDefEqStuckEx := true,
/// transparency := .instances, foApprox := true, ctxApprox := true, constApprox := false,
/// univApprox := false }`), and the others stayed the caller's: under `simp` (`zetaDelta := false`)
/// a query does not see through a `let` variable's value, so `Field F` for `let F := RatFunc K`
/// finds no instance there (spec 036 FR3).
fn query_config(_m: &MetaM<'_>) -> lean_types::lean::meta::basic::Config {
    lean::synth_instance_config()
}

fn synth_instance_search(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Nat,
    parent_recording: bool,
) -> MetaResult<Option<Expr>> {
    let local_insts = m.local_instances().clone();
    let ty = m.instantiate_mvars(ty);
    let pre = cache::preprocess(m, ty)?;
    let ty = pre.r#type().clone();
    let cache_key_type = pre.cache_key_type().clone();
    let kind = pre.kind();
    let tracing = is_tracing_enabled_for(m.inner(), C_SYNTH.get());
    let exporting = m.env().is_exporting();
    let raw_key = SynthInstanceCacheKey::mk(
        local_insts.clone(),
        cache_key_type.clone(),
        m.ctx().synth_pending_depth().clone(),
        max_result_size.clone(),
        m.inner().ctx().option_flags(),
        tracing,
        exporting,
        LArray::new(),
    );
    let max_size = max_result_size.saturating_usize();
    let run_search = |m: &mut MetaM<'_>| -> MetaResult<Option<AbstractMVarsResult>> {
        m.with_new_mctx_depth(true, |m| {
            let t = if kind == PreprocessKind::MvarsNoOutputParams {
                ty.clone()
            } else {
                cache::preprocess_out_param(m, ty.clone())?
            };
            // Native type class resolution (spec 023 FR83, spec 006 FR11): every resolution runs on
            // slean-meta-arena.
            use crate::meta::arena::synth_shadow::{Native, native_main};
            let before = m.mctx();
            let ngen = m.inner().with_state(|s| s.ngen().clone());
            match native_main(m, &raw_key, &ty, &t, max_size, before, ngen)? {
                Native::Answer(res) => Ok(res),
                Native::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                // spec 023 FR34: Lean's own `getInstances` throws it, with its message.
                Native::NotAClass => get_instances_lazy(m, t.clone()).map(|_| None),
                // spec 023 FR34: `getUnfoldableConst?`'s exception, or `getFunInfo`'s, where the
                // search met the constant.
                Native::Thrown(t) => t.throw(m),
                Native::InferFailed(t) => crate::meta::arena::throw_infer_failed(m, t),
            }
        })
    };
    let serve = |m: &mut MetaM<'_>, entry: SynthInstanceCacheEntry| -> MetaResult<Option<Expr>> {
        trace_m(m, C_CACHE.get(), |_| m!("cached: ", ty))?;
        // The used entry's dependencies become dependencies of the enclosing query, if any.
        if parent_recording {
            let deps = entry.deps().clone();
            m.inner_mut().state().update(|s| {
                let merged = cache::merge_into(&deps, s.recorded_deps().clone());
                s.with_recorded_deps(merged)
            });
        }
        check_hit(m, &ty, kind, entry.result_q(), &run_search)?;
        let result =
            cache::apply_cached_abstract_result_q(m, ty.clone(), entry.result_q().clone())?;
        let result: Option<Expr> = result.get().cloned();
        trace_m(m, C_SYNTH.get(), |_| {
            m!("result ", opt_expr_message(&result), " (cached)")
        })?;
        Ok(result)
    };
    // A query repeated in the same context is found under the key as it is, without normalizing it.
    if let Some(entry) = cache::find_cached_result_q(m, raw_key.clone())?
        .get()
        .cloned()
    {
        return serve(m, entry);
    }
    // The query keyed by its type alone: its entries hold where the local instances of the classes
    // their search consulted agree with the current ones.
    let type_st = if kind == PreprocessKind::NoMVars {
        cache::normalize_type_q(m, &cache_key_type)?
    } else {
        None
    };
    let base_key = match &type_st {
        Some(st) => cache::extend_joint_q(m, st, &cache_key_type, &[])?.map(|b| {
            raw_key
                .clone()
                .with_local_insts(LArray::new())
                .with_type(b.norm_type().clone())
                .with_norm_f_var_types(b.fvar_types().clone())
        }),
        None => None,
    };
    if let (Some(base_key), Some(st)) = (&base_key, &type_st)
        && let Some((entry, ctx)) =
            cache::find_relevant_result_q(m, base_key, st, &cache_key_type, &local_insts)?
    {
        // Stored under the raw key as well: repeated queries in one context must return the same
        // result object, which re-instantiating the entry on every hit would not, and consumers
        // relying on pointer identity for sharing would pay deep structural work for every copy.
        use lean_types::lean::meta::basic::SynthInstanceSharedEntryApi as _;
        let shared = entry.to_synth_instance_cache_entry();
        let result = lean_types::Option::from_option(shared.result_q().get().map(|r| {
            let ex = lean::expr_instantiate_rev(r.expr(), ctx.idx2fvar());
            r.clone().with_expr(ex)
        }));
        let entry = SynthInstanceCacheEntry::mk(shared.deps().clone(), result);
        cache::modify_synth_cache(m, false, |c| {
            cache::insert_raw(c, raw_key.clone(), entry.clone())
        });
        return serve(m, entry);
    }
    trace_m(m, C_CACHE.get(), |_| m!("new: ", ty))?;
    let abst = lean_types::Option::from_option(run_search(m)?);
    let result = cache::apply_abstract_result_q(m, ty.clone(), abst.clone())?;
    let result_opt: Option<Expr> = result.get().cloned();
    trace_m(m, C_SYNTH.get(), |_| {
        m!("result ", opt_expr_message(&result_opt))
    })?;
    let log = m.inner().with_state(|s| s.recorded_deps().clone());
    cache::cache_result(m, raw_key, &log, kind as u8, &abst, result.clone())?;
    if let (Some(base_key), Some(st)) = (base_key, &type_st) {
        cache::cache_relevant_result(
            m,
            base_key,
            st,
            &cache_key_type,
            &local_insts,
            &log,
            kind as u8,
            &abst,
            result,
        )?;
    }
    Ok(result_opt)
}

/// `synthInstance? type maxResultSize?`: under `profileitM Exception "typeclass inference"`
/// (decl `type.getAppFn.constName?.getD .anonymous`) when the profiler is on.
pub fn synth_instance_opt(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Option<Expr>> {
    let opts = m.options().clone();
    if !lean::get_profiler(&opts) {
        return synth_instance_core(m, ty, max_result_size);
    }
    let decl = ty
        .get_app_fn()
        .const_name()
        .cloned()
        .unwrap_or_else(Name::anonymous);
    lean::profileit_meta(m, "typeclass inference", &opts, decl, move |m| {
        synth_instance_core(m, ty.clone(), max_result_size.clone())
    })
}

/// `catchInternalId isDefEqStuckExceptionId x h`.
fn catch_def_eq_stuck<T>(
    m: &mut MetaM<'_>,
    x: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
    h: impl FnOnce(&mut MetaM<'_>) -> MetaResult<T>,
) -> MetaResult<T> {
    let id = lean::is_def_eq_stuck_exception_id();
    catch_internal_id(m, id, x, |m, _| h(m))
}

/// `trySynthInstance type maxResultSize?`: `some r`, `none`, or `undef` when stuck.
pub fn try_synth_instance(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<crate::meta::basic::LOption<Expr>> {
    use crate::meta::basic::LOption;
    catch_def_eq_stuck(
        m,
        |m| {
            Ok(match synth_instance_opt(m, ty, max_result_size)? {
                Some(e) => LOption::Some(e),
                None => LOption::None,
            })
        },
        |_| Ok(LOption::Undef),
    )
}

/// `throwFailedToSynthesize type`.
pub fn throw_failed_to_synthesize<T>(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<T> {
    let diag = lean::use_diagnostic_msg();
    throw_error(m, m!("failed to synthesize", indent_expr(ty), diag))
}

/// `synthInstance type maxResultSize?`.
pub fn synth_instance(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<Nat>,
) -> MetaResult<Expr> {
    catch_def_eq_stuck(
        m,
        |m| match synth_instance_opt(m, ty.clone(), max_result_size)? {
            Some(e) => Ok(e),
            None => throw_failed_to_synthesize(m, &ty),
        },
        |m| throw_failed_to_synthesize(m, &ty),
    )
}

#[allow(dead_code)]
/// `toString e` for an expression (`Expr.dbgToString`).
fn expr_to_string(e: &Expr) -> String {
    lean::expr_dbg_to_string(e).as_str().to_string()
}

/// `fmt` in `checkHit`: `none` or the result's expression.
fn fmt_abst(r: &lean_types::Option<AbstractMVarsResult>) -> String {
    match r.get() {
        None => "none".to_string(),
        Some(a) => expr_to_string(a.expr()),
    }
}

/// `a.numMVars == b.numMVars && a.paramNames == b.paramNames && a.expr == b.expr`.
fn abst_eq(a: &AbstractMVarsResult, b: &AbstractMVarsResult) -> bool {
    let (pa, pb) = (a.param_names(), b.param_names());
    a.mvars().len() == b.mvars().len()
        && pa.len() == pb.len()
        && pa.iter().zip(pb.iter()).all(|(x, y)| x == y)
        && a.expr() == b.expr()
}

/// `checkHit served?` in `synthInstanceCore?`: with `debug.synthInstance.checkCacheHits`,
/// recompute a served cache entry (state changes discarded, heartbeats not charged) and panic
/// when it differs.
fn check_hit(
    m: &mut MetaM<'_>,
    ty: &Expr,
    kind: PreprocessKind,
    served: &lean_types::Option<AbstractMVarsResult>,
    run_search: &dyn Fn(&mut MetaM<'_>) -> MetaResult<Option<AbstractMVarsResult>>,
) -> MetaResult<()> {
    let (name, default) = lean::check_cache_hits_option();
    if !crate::data::data::options::get_bool(m.options(), &name, default) {
        return Ok(());
    }
    let heartbeats = core_lean::get_num_heartbeats();
    let saved = m.save_state()?;
    let attempt = |m: &mut MetaM<'_>| -> MetaResult<lean_types::Option<AbstractMVarsResult>> {
        let hb = core_lean::get_num_heartbeats();
        let ctx = m.inner().ctx();
        let cctx = crate::core::rt::core_m::copy_of(&ctx)
            .with_to_cold(crate::core::rt::core_m::copy_of(ctx.to_cold()).with_init_heartbeats(hb));
        m.with_inner(
            |c| c.rebind(&cctx),
            |m| {
                let abst = with_options_unrestricted_meta(
                    m,
                    |o| core_lean::options_set_bool(o, name.clone(), false),
                    run_search,
                )?;
                let abst = lean_types::Option::from_option(abst);
                try_catch(
                    m,
                    |m| {
                        let applied = cache::apply_abstract_result_q(m, ty.clone(), abst.clone())?;
                        Ok(cache::cache_value_q(kind as u8, &abst, applied))
                    },
                    |_, ex: Exception| match ex.view() {
                        ExceptionView::Internal { .. } => Ok(served.clone()),
                        _ => Err(ex),
                    },
                )
            },
        )
    };
    let fresh: Result<lean_types::Option<AbstractMVarsResult>, String> = match try_catch(
        m,
        |m| attempt(m).map(Ok),
        |_, ex: Exception| {
            let msg = core_lean::message_data_to_string(core_lean::exception_to_message_data(ex));
            Ok(Err(format!("exception: {}", msg.as_str())))
        },
    ) {
        Ok(f) => f,
        Err(ex) => {
            m.restore(&saved)?;
            return Err(ex);
        }
    };
    m.restore(&saved)?;
    core_lean::set_num_heartbeats(heartbeats);
    let mismatch = match &fresh {
        Err(e) => Some(e.clone()),
        Ok(a) => match (a.get(), served.get()) {
            (None, None) => None,
            (Some(x), Some(y)) if abst_eq(x, y) => None,
            _ => Some(fmt_abst(a)),
        },
    };
    if let Some(fresh) = mismatch {
        let msg = format!(
            "type class resolution cache hit differs from recomputation for\n  {}\ncached: {}\nrecomputed: {}\na dependency of the entry was not recorded",
            expr_to_string(ty),
            fmt_abst(served),
            fresh
        );
        panic_cache_hit_differs(&msg);
    }
    Ok(())
}

/// `Core.withOptionsUnrestricted f x` seen from `MetaM`.
pub fn with_options_unrestricted_meta<R>(
    m: &mut MetaM<'_>,
    f: impl FnOnce(Options) -> Options,
    k: &dyn Fn(&mut MetaM<'_>) -> R,
) -> R {
    let options = f(m.options().clone());
    let flags = core_lean::option_flags_of_options(&options);
    let diag = flags & crate::core::rt::core_m::OPTION_FLAG_DIAG != 0;
    if core_lean::kernel_is_diagnostics_enabled(&m.env()) != diag {
        m.inner_mut()
            .modify_env(|env| core_lean::kernel_enable_diag(env, diag));
    }
    let max_rec_depth = crate::core::rt::options::max_rec_depth(&options);
    let ctx = m.inner().ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(max_rec_depth);
    let cctx =
        lean_types::lean::core_m::ContextApi::with_option_flags(ctx.with_to_cold(cold), flags);
    m.with_inner(|c| c.rebind(&cctx), |m| k(m))
}

/// `synthPendingImp mvarId` (`@[export lean_synth_pending]`): a pending instance-implicit
/// metavariable synthesized by type class resolution, under `maxSynthPendingDepth`.
pub fn synth_pending(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
    m.with_inc_rec_depth(|m| {
        m.with_mvar_context(&mvar_id, |m| {
            let decl = m.get_mvar_decl(&mvar_id)?;
            if decl.kind() == MetavarKind::SyntheticOpaque {
                return Ok(false);
            }
            let ty = decl.r#type().clone();
            if m.is_class(ty.clone())?.is_none() {
                return Ok(false);
            }
            let max =
                get_recorded_option_nat(m.inner_mut(), lean::max_synth_pending_depth_option())?;
            let depth = m.ctx().synth_pending_depth().clone();
            if depth > max {
                trace_m(m, C_SYNTH_PENDING.get(), |_| {
                    m!("too many nested synthPending invocations")
                })?;
                lean::record_synth_pending_failure(m, ty)?;
                return Ok(false);
            }
            // `withIncSynthPending`.
            let ctx = crate::core::rt::core_m::copy_of(m.ctx())
                .with_synth_pending_depth(depth.add(&Nat::small(1)));
            m.with_meta_ctx(&ctx, |m| {
                trace_m(m, C_SYNTH_PENDING.get(), |_| {
                    m!("synthPending ", Expr::mvar(mvar_id.clone()))
                })?;
                let val = catch_def_eq_stuck(m, |m| synth_instance_opt(m, ty, None), |_| Ok(None))?;
                match val {
                    None => Ok(false),
                    Some(val) => {
                        if is_assigned(m, &mvar_id) {
                            Ok(false)
                        } else {
                            assign(m, mvar_id.clone(), val);
                            Ok(true)
                        }
                    }
                }
            })
        })
    })
}

/// The ported entry points with the signatures of their compiled declarations, for the generated
/// exports (by its `#[lean_export]` attributes).
pub mod exports {

    /// `SynthInstance.getInstances type`.
    pub fn get_instances(
        m: &mut MetaM<'_>,
        ty: Expr,
    ) -> MetaResult<LArray<lean_types::lean::meta::synth_instance::Instance>> {
        use lean_types::lean::meta::synth_instance::InstanceApi as _;
        Ok(LArray::from_vec(
            super::get_instances(m, ty)?
                .into_iter()
                .map(|i| {
                    lean_types::lean::meta::synth_instance::Instance::mk(
                        i.val,
                        i.synth_order,
                        i.fresh_levels,
                    )
                })
                .collect(),
        ))
    }

    use super::*;
    use lean_types::lean::data::l_option::LOption as LeanLOption;

    /// `synthInstance? type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstance?", boxed)]
    pub fn synth_instance_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        synth_instance_opt(m, ty, max_result_size.get().cloned())
            .map(lean_types::Option::from_option)
    }

    /// `trySynthInstance type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.trySynthInstance", boxed)]
    pub fn try_synth_instance(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<LeanLOption<Expr>> {
        use crate::meta::basic::LOption;
        Ok(
            match super::try_synth_instance(m, ty, max_result_size.get().cloned())? {
                LOption::None => LeanLOption::none(),
                LOption::Undef => LeanLOption::undef(),
                LOption::Some(e) => LeanLOption::some(e),
            },
        )
    }

    /// `synthInstance type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstance", boxed)]
    pub fn synth_instance(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<Expr> {
        super::synth_instance(m, ty, max_result_size.get().cloned())
    }

    /// `synthPendingImp mvarId` (`@[export lean_synth_pending]`).
    #[lean_obj::lean_export("_private.Lean.Meta.SynthInstance.0.Lean.Meta.synthPendingImp", symbol = "lean_synth_pending", owned_slots = [0, 1, 2, 3], boxed)]
    pub fn synth_pending_imp(m: &mut MetaM<'_>, mvar_id: MVarId) -> MetaResult<bool> {
        super::synth_pending(m, mvar_id)
    }
}

// ---------------------------------------------------------------------------------------------
// The query's preprocessing, the cache and its free-variable normalization (`preprocess` to
// `cacheResult` in Lean/Meta/SynthInstance.lean).

pub mod cache {
    use super::*;
    use crate::meta::basic::TransparencyMode;
    use lean_obj::closure::Closure;
    use lean_types::lean::meta::synth_instance::PreprocessResult;
    use slean_rt::containers::{PersistentHashMapExt, PersistentHashSetExt};

    use lean_types::lean::core_m::RecordedDeps;
    use lean_types::lean::meta::basic::{
        SynthInstanceCache, SynthInstanceRelevantLocalInsts, SynthInstanceSharedEntry,
    };

    crate::static_name! {
        N_WILD = "__wild__";
    }

    /// `SynthInstanceCache`.
    pub(crate) type Cache = SynthInstanceCache;

    /// `i ∈ positions`.
    fn contains_pos(positions: &LArray<Nat>, i: usize) -> bool {
        positions.iter().any(|p| p.to_small() == Some(i))
    }

    /// The class `declName`'s output parameter positions and output universe positions
    /// (`getOutParamPositions?`, `getOutLevelParamPositions?`), when it is a class.
    fn out_positions(env: &Environment, decl_name: &Name) -> Option<(LArray<Nat>, LArray<Nat>)> {
        let pos = crate::env::class::get_out_param_positions_q(env.clone(), decl_name);
        let pos = pos.get()?.clone();
        let lvl = crate::env::class::get_out_level_param_positions_q(env.clone(), decl_name);
        let Some(lvl) = lvl.get() else {
            unreachable!("a class has output universe positions")
        };
        Some((pos, lvl.clone()))
    }

    /// `preprocess type`: the query in weak head normal form under its binders, its cache key type
    /// (output parameters and their universes replaced by wildcards), and its kind.
    pub fn preprocess(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<PreprocessResult> {
        m.forall_telescope_reducing(ty, false, false, |m, xs, type_body| {
            let xs_arr = expr_array(xs);
            let type_body = m.whnf(type_body)?;
            let fvars = |m: &mut MetaM<'_>, e: Expr| {
                lean::mk_forall_fvars(m, &xs_arr, e, false, true, true, BinderInfo::Implicit)
            };
            let ty = fvars(m, type_body.clone())?;
            let plain = |ty: Expr, kind| Ok(PreprocessResult::mk(ty.clone(), ty, kind));
            if !ty.has_mvar() {
                return plain(ty, PreprocessKind::NoMVars);
            }
            if type_body.is_const() {
                return plain(ty, PreprocessKind::MvarsNoOutputParams);
            }
            let c = type_body.get_app_fn().clone();
            let ExprView::Const { decl_name, us } = c.view() else {
                return plain(ty, PreprocessKind::MvarsNoOutputParams);
            };
            let Some((out_pos, out_lvl)) = out_positions(&m.env(), decl_name) else {
                return plain(ty, PreprocessKind::MvarsNoOutputParams);
            };
            if out_pos.len() == 0 && out_lvl.len() == 0 {
                return plain(ty, PreprocessKind::MvarsNoOutputParams);
            }
            let c = if out_lvl.len() == 0 {
                c.clone()
            } else {
                let wild = Level::param(N_WILD.get().clone());
                let us: Vec<Level> = us
                    .iter()
                    .enumerate()
                    .map(|(i, u)| {
                        if contains_pos(&out_lvl, i) {
                            wild.clone()
                        } else {
                            u.clone()
                        }
                    })
                    .collect();
                Expr::r#const(decl_name.clone(), List::from_vec(us))
            };
            // `norm`: the arguments at output positions replaced by the wildcard.
            let wild = Expr::fvar(FVarId::mk(N_WILD.get().clone()));
            let args = type_body.get_app_args();
            let mut e = c;
            for (i, a) in args.into_iter().enumerate() {
                let a = if contains_pos(&out_pos, i) {
                    wild.clone()
                } else {
                    a
                };
                e = Expr::app(e, a);
            }
            let cache_key_type = fvars(m, e)?;
            Ok(PreprocessResult::mk(
                ty,
                cache_key_type,
                PreprocessKind::MvarsOutputParams,
            ))
        })
    }

    /// `preprocessOutParam type`: the query with fresh metavariables at output parameter positions
    /// and fresh universe metavariables at output universe positions.
    pub fn preprocess_out_param(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
        m.forall_telescope(ty.clone(), false, |m, xs, type_body| {
            if type_body.is_const() {
                return Ok(ty.clone());
            }
            let c = type_body.get_app_fn().clone();
            let ExprView::Const { decl_name, us } = c.view() else {
                return Ok(ty.clone());
            };
            let Some((out_pos, out_lvl)) = out_positions(&m.env(), decl_name) else {
                return Ok(ty.clone());
            };
            if out_pos.len() == 0 && out_lvl.len() == 0 {
                return Ok(ty.clone());
            }
            let c = if out_lvl.len() == 0 {
                c.clone()
            } else {
                let mut ls = Vec::new();
                for (i, u) in us.iter().enumerate() {
                    ls.push(if contains_pos(&out_lvl, i) {
                        m.mk_fresh_level_mvar()?
                    } else {
                        u.clone()
                    });
                }
                Expr::r#const(decl_name.clone(), List::from_vec(ls))
            };
            let mut args = type_body.get_app_args();
            if out_pos.len() > 0 {
                // `preprocessArgs (← inferType c) 0 args`.
                let mut t = m.infer_type(c.clone())?;
                for i in 0..args.len() {
                    t = m.whnf(t)?;
                    let ExprView::ForallE {
                        binder_type, body, ..
                    } = t.view()
                    else {
                        return throw_error(
                            m,
                            m!("type class resolution failed, insufficient number of arguments"),
                        );
                    };
                    if contains_pos(&out_pos, i) {
                        args[i] = lean::mk_fresh_expr_mvar(
                            m,
                            Some(binder_type.clone()),
                            MetavarKind::Natural,
                            Name::anonymous(),
                        )?;
                    }
                    let next = slean_leanobj::instantiate::instantiate1(body, &args[i]);
                    t = next;
                }
            }
            let e = lean::mk_app_n(c, &LArray::from_vec(args));
            lean::mk_forall_fvars(
                m,
                &expr_array(xs),
                e,
                false,
                true,
                true,
                BinderInfo::Implicit,
            )
        })
    }

    /// `assignOutParams type result`: whether `result`'s type unifies with the query (assigning
    /// its output parameters), at default transparency with synthetic opaque metavariables
    /// assignable.
    pub fn assign_out_params(m: &mut MetaM<'_>, ty: Expr, result: Expr) -> MetaResult<bool> {
        let result_type = m.infer_type(result)?;
        let def_eq = m.with_transparency(TransparencyMode::Default, |m| {
            with_assignable_synthetic_opaque(m, |m| m.is_def_eq(ty.clone(), result_type.clone()))
        })?;
        if !def_eq {
            trace_m(m, C_SYNTH.get(), |_| {
                m!(
                    lean::cross_emoji().as_str().to_string(),
                    " result type",
                    indent_expr(&result_type),
                    "\nis not definitionally equal to",
                    indent_expr(&ty)
                )
            })?;
        }
        Ok(def_eq)
    }

    /// `withAssignableSyntheticOpaque x`.
    fn with_assignable_synthetic_opaque<R>(
        m: &mut MetaM<'_>,
        k: impl FnOnce(&mut MetaM<'_>) -> MetaResult<R>,
    ) -> MetaResult<R> {
        let ctx = m.context().clone();
        let cfg = lean::context_config(&ctx).with_assign_synthetic_opaque(true);
        let ctx = ctx.with_keyed_config(lean::config_to_config_with_key(cfg));
        m.with_meta_ctx(&ctx, k)
    }

    /// `decl.value?`: a let-bound variable's value, unless it is nondependent (`have`).
    fn decl_value(d: &LocalDecl) -> Option<Expr> {
        match d.view() {
            lean_types::lean::local_context::LocalDeclView::Ldecl {
                value,
                nondep: false,
                ..
            } => Some(value.clone()),
            _ => None,
        }
    }

    /// `checkMayHaveSideEffects result`: whether a metavariable is reachable from `result` or from
    /// the types and values of its free variables, transitively.
    pub fn check_may_have_side_effects(m: &mut MetaM<'_>, result: Expr) -> MetaResult<bool> {
        if result.has_expr_mvar() || result.has_level_mvar() {
            return Ok(true);
        }
        let mut s = crate::data::util::collect_fvars::collect_fvars(
            crate::data::util::collect_fvars::inst_empty_collection_state(),
            result.clone(),
        );
        let mut i = 0;
        while let Some(id) = s.fvar_ids().get(i).cloned() {
            let decl = m.get_fvar_decl(&id)?;
            let ty = m.instantiate_mvars(decl.type_().clone());
            if ty.has_expr_mvar() || ty.has_level_mvar() {
                return Ok(true);
            }
            s = crate::data::util::collect_fvars::collect_fvars(s, ty.clone());
            if let Some(v) = decl_value(&decl) {
                let v = m.instantiate_mvars(v.clone());
                if v.has_expr_mvar() || v.has_level_mvar() {
                    return Ok(true);
                }
                s = crate::data::util::collect_fvars::collect_fvars(s, v.clone());
            }
            i += 1;
        }
        Ok(false)
    }

    /// `applyAbstractResult? type abstResult?`: the search's result opened in the current
    /// metavariable context, its output parameters assigned, and checked when that may propagate
    /// universe constraints.
    pub fn apply_abstract_result_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        abst: lean_types::Option<AbstractMVarsResult>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let Some(abst) = abst.get() else {
            return Ok(lean_types::Option::none());
        };
        let opened = lean::open_abstract_mvars_result(m, abst.clone())?;
        let result = opened.snd().snd().clone();
        if !assign_out_params(m, ty, result.clone())? {
            return Ok(lean_types::Option::none());
        }
        let result = m.instantiate_mvars(result);
        if !check_may_have_side_effects(m, result.clone())? {
            return Ok(lean_types::Option::some(result));
        }
        // spec 023 FR85: natively, Meta's check where the engine declines.
        crate::meta::arena::check(m, &result, |m| {
            crate::meta::check::exports::check(m, result.clone(), TransparencyMode::All).map(|_| ())
        })?;
        Ok(lean_types::Option::some(result))
    }

    /// `o.find? n == o'.find? n` on options (`DataValue`'s `BEq`).
    fn same_option(a: &Options, b: &Options, n: &Name) -> bool {
        let x = crate::data::data::options::find_q(a, n);
        let y = crate::data::data::options::find_q(b, n);
        match (x.get(), y.get()) {
            (None, None) => true,
            (Some(x), Some(y)) => {
                let beq = Closure::from_obj(
                    crate::lean_globals::lean::data::kv_map::INST_B_EQ_DATA_VALUE
                        .get()
                        .clone()
                        .into_obj(),
                );
                let r = beq.apply2(x.clone().into_obj(), y.clone().into_obj());
                r.unbox() == Some(1)
            }
            _ => false,
        }
    }

    /// `validOptionAccesses opts log`.
    fn valid_option_accesses(opts: &Options, log: &RecordedDeps) -> bool {
        log.options()
            .iter()
            .all(|n| same_option(opts, log.base(), n))
    }

    /// `validEnvDeps env deps`: while `trackedGen` is still `baseTrackedGen` and no change was
    /// logged since, nothing can have changed; else every recorded extension generation, every
    /// recorded class's instance changes (usually the very list recorded) and the declaration log
    /// still agree.
    fn valid_env_deps(env: &Environment, deps: &RecordedDeps) -> bool {
        (*deps.base_tracked_gen() == lean::environment_tracked_gen(env)
            && deps.base_change_log_pos() == env.decl_change_log().size())
            || (deps
                .ext_gens()
                .iter()
                .all(|d| crate::env::environment::env_ext_get_gen_at(env, d.fst()) == *d.snd())
                && deps.inst_class_changes().iter().all(|d| {
                    let l = crate::meta::instances::get_instance_class_changes(env, d.fst());
                    l.as_obj().ptr_eq(d.snd().as_obj()) || inst_changes_beq(&l, d.snd())
                })
                && crate::env::environment::check_decl_change_log(
                    env.clone(),
                    deps.base_change_log_pos(),
                    deps.base_const_gen().clone(),
                ))
    }

    /// `RecordedDeps.mergeInto child parent`: the child's dependencies added to the parent's (a
    /// lookup the parent's base answers differently was served by a write the parent opened, and is
    /// none of its dependencies; the parent keeps its earlier generations and change lists).
    pub fn merge_into(child: &RecordedDeps, parent: RecordedDeps) -> RecordedDeps {
        let mut options = parent.options().clone();
        for n in child.options().iter() {
            if options.iter().any(|x| x == n) || !same_option(parent.base(), child.base(), n) {
                continue;
            }
            options = options.push(n.clone());
        }
        let mut ext_gens = parent.ext_gens().clone();
        for d in child.ext_gens().iter() {
            if ext_gens.iter().any(|x| x.fst() == d.fst()) {
                continue;
            }
            ext_gens = ext_gens.push(d.clone());
        }
        let mut classes = parent.local_inst_classes().clone();
        for n in child.local_inst_classes().iter() {
            if !classes.iter().any(|x| x == n) {
                classes = classes.push(n.clone());
            }
        }
        let mut changes = parent.inst_class_changes().clone();
        for d in child.inst_class_changes().iter() {
            if !changes.iter().any(|x| x.fst() == d.fst()) {
                changes = changes.push(d.clone());
            }
        }
        parent
            .with_options(options)
            .with_ext_gens(ext_gens)
            .with_local_inst_classes(classes)
            .with_inst_class_changes(changes)
    }

    /// `l == l'` on `List InstanceChange` (its derived `BEq`).
    fn inst_changes_beq(
        a: &List<lean_types::lean::core_m::InstanceChange>,
        b: &List<lean_types::lean::core_m::InstanceChange>,
    ) -> bool {
        use lean_types::lean::core_m::InstanceChangeView as V;
        let (a, b): (Vec<_>, Vec<_>) = (a.iter().collect(), b.iter().collect());
        a.len() == b.len()
            && a.iter()
                .zip(b.iter())
                .all(|(x, y)| match (x.view(), y.view()) {
                    (
                        V::Add {
                            val: v1,
                            priority: p1,
                            synth_order: s1,
                        },
                        V::Add {
                            val: v2,
                            priority: p2,
                            synth_order: s2,
                        },
                    ) => {
                        v1 == v2
                            && p1 == p2
                            && s1.len() == s2.len()
                            && s1.iter().zip(s2.iter()).all(|(i, j)| i == j)
                    }
                    (V::Erase { decl_name: n1 }, V::Erase { decl_name: n2 }) => n1 == n2,
                    _ => false,
                })
    }

    /// `a == b` on `LocalInstances`: `LocalInstance`'s `BEq` compares the `fvar`s.
    fn local_insts_beq(a: &LArray<LocalInstance>, b: &LArray<LocalInstance>) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x.fvar() == y.fvar())
    }

    fn exprs_beq(a: &LArray<Expr>, b: &LArray<Expr>) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
    }

    /// `a == b` on `SynthInstanceRelevantLocalInsts` (its derived `BEq`).
    fn relevant_beq(
        a: &SynthInstanceRelevantLocalInsts,
        b: &SynthInstanceRelevantLocalInsts,
    ) -> bool {
        same_names(a.classes(), b.classes())
            && local_insts_beq(a.canon_local_insts(), b.canon_local_insts())
            && exprs_beq(a.fvar_types(), b.fvar_types())
    }

    /// `maxSharedEntries`: the shared entries (for different local instances) kept under one key.
    const MAX_SHARED_ENTRIES: usize = 64;

    /// `maxSharedEntries`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.SynthInstance.0.Lean.Meta.maxSharedEntries",
        module = "Lean.Meta.SynthInstance"
    )]
    fn max_shared_entries() -> lean_obj::Nat {
        lean_obj::Nat::small(MAX_SHARED_ENTRIES)
    }

    /// `sameOptionAccesses a b`: the same option lookups with the same answers.
    fn same_option_accesses(a: &SynthInstanceCacheEntry, b: &SynthInstanceCacheEntry) -> bool {
        same_names(a.deps().options(), b.deps().options())
            && same_options(a.deps().base(), b.deps().base())
    }

    /// `SynthInstanceCache.insertRaw c key entry`: `entry` first in `c.raw`, then the entries of
    /// `key` that recorded other option lookups or answers.
    pub fn insert_raw(
        c: SynthInstanceCache,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) -> SynthInstanceCache {
        c.update_raw(|raw| {
            raw.alter(key, |entries| {
                let mut kept = vec![entry.clone()];
                if let Some(es) = entries {
                    kept.extend(
                        es.iter()
                            .filter(|e| !same_option_accesses(e, &entry))
                            .cloned(),
                    );
                }
                Some(List::from_vec(kept))
            })
        })
    }

    /// `SynthInstanceCache.insertShared c key entry`: like [`insert_raw`] in `c.shared`, replacing
    /// only the entries for the same local instances, and keeping the newest `maxSharedEntries`.
    fn insert_shared(
        c: SynthInstanceCache,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceSharedEntry,
    ) -> SynthInstanceCache {
        c.update_shared(|shared| {
            shared.alter(key, |entries| {
                let mut kept = vec![entry.clone()];
                if let Some(es) = entries {
                    let e0 = entry.to_synth_instance_cache_entry();
                    kept.extend(
                        es.iter()
                            .filter(|e| {
                                !same_option_accesses(e.to_synth_instance_cache_entry(), e0)
                                    || !relevant_beq(e.relevant(), entry.relevant())
                            })
                            .take(MAX_SHARED_ENTRIES - 1)
                            .cloned(),
                    );
                }
                Some(List::from_vec(kept))
            })
        })
    }

    fn same_names(a: &LArray<Name>, b: &LArray<Name>) -> bool {
        a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
    }

    /// `a == b` on options (`instBEqOptions`).
    fn same_options(a: &Options, b: &Options) -> bool {
        let beq = Closure::from_obj(
            crate::lean_globals::lean::data::options::INST_B_EQ
                .get()
                .clone()
                .into_obj(),
        );
        beq.apply2(a.clone().into_obj(), b.clone().into_obj())
            .unbox()
            == Some(1)
    }

    /// `modifySynthCache f persist`: `f` applied to the transient tier, and to the persistent tier
    /// when `persist` (not through `Meta.modifyEnv`, which would clear `Meta.Cache`).
    pub fn modify_synth_cache(
        m: &mut MetaM<'_>,
        persist: bool,
        f: impl Fn(SynthInstanceCache) -> SynthInstanceCache,
    ) {
        if persist {
            m.inner_mut().state().update(|s| {
                let env = s.env().clone();
                let c = crate::meta::cache_keys::environment_synth_cache(&env);
                s.with_env(crate::meta::cache_keys::environment_set_synth_cache(
                    env,
                    f(c),
                ))
            });
        }
        crate::meta::imports::modify_meta_cache_field(
            m,
            crate::meta::imports::CACHE_SYNTH_INSTANCE,
            f,
        );
    }

    /// `findCachedResult? key`: the entry for `key` whose recorded dependencies hold now, from the
    /// transient tier or else the persistent one, re-stamped when the environment moved on.
    pub fn find_cached_result_q(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
    ) -> MetaResult<lean_types::Option<SynthInstanceCacheEntry>> {
        let opts = m.options().clone();
        let env = m.env();
        let find = |c: &SynthInstanceCache| -> Option<SynthInstanceCacheEntry> {
            c.raw()
                .find(&key)?
                .iter()
                .find(|e| valid_option_accesses(&opts, e.deps()) && valid_env_deps(&env, e.deps()))
                .cloned()
        };
        let transient = m.with_state(|s| s.cache().synth_instance().clone());
        // spec 027 FR12: what the transient tier holds for `key` decides the path (the persistent
        // one is the environment's, which a replay memo's entry is keyed by).
        let (entry, persistent) = if let Some(e) = find(&transient) {
            (e, false)
        } else if let Some(e) = find(&crate::meta::cache_keys::environment_synth_cache(&env)) {
            (e, true)
        } else {
            return Ok(lean_types::Option::none());
        };
        let tgen = lean::environment_tracked_gen(&env);
        let pos = env.decl_change_log().size().clone();
        let entry = if *entry.deps().base_tracked_gen() != tgen
            || *entry.deps().base_change_log_pos() != pos
        {
            // Re-stamped, so that later lookups skip the environment checks just done.
            let deps = entry
                .deps()
                .clone()
                .with_base_tracked_gen(tgen)
                .with_base_change_log_pos(pos);
            let entry = entry.with_deps(deps);
            if persistent {
                m.inner_mut().state().update(|s| {
                    let env = s.env().clone();
                    let c = crate::meta::cache_keys::environment_synth_cache(&env);
                    s.with_env(crate::meta::cache_keys::environment_set_synth_cache(
                        env,
                        insert_raw(c, key.clone(), entry.clone()),
                    ))
                });
            } else {
                crate::meta::imports::modify_meta_cache_field(
                    m,
                    crate::meta::imports::CACHE_SYNTH_INSTANCE,
                    |c| insert_raw(c, key.clone(), entry.clone()),
                );
            }
            entry
        } else {
            entry
        };
        Ok(lean_types::Option::some(entry))
    }

    /// `applyCachedAbstractResult? type abstResult?`: a closed result needs no `check` again.
    pub fn apply_cached_abstract_result_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        abst: lean_types::Option<AbstractMVarsResult>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        let Some(a) = abst.get() else {
            return Ok(lean_types::Option::none());
        };
        if a.mvars().len() == 0 && a.param_names().len() == 0 {
            let e = a.expr().clone();
            if !assign_out_params(m, ty, e.clone())? {
                return Ok(lean_types::Option::none());
            }
            return Ok(lean_types::Option::some(e));
        }
        apply_abstract_result_q(m, ty, abst)
    }

    /// `SynthNorm.State`.
    #[derive(Clone)]
    pub struct NormState {
        fvar_set: lean_types::lean::data::persistent_hash_set::PersistentHashSet<FVarId>,
        idx2fvar: Vec<Expr>,
        types: Vec<Expr>,
        bail: bool,
    }

    impl Default for NormState {
        fn default() -> Self {
            NormState {
                fvar_set: PersistentHashSetExt::empty(),
                idx2fvar: Vec::new(),
                types: Vec::new(),
                bail: false,
            }
        }
    }

    /// `SynthNorm.addFVars e`: the free variables of `e` and, transitively, of their types, each
    /// after those its type mentions; `bail` on a let-bound variable or a type with an unassigned
    /// metavariable.
    fn add_fvars(m: &mut MetaM<'_>, st: &mut NormState, e: &Expr) -> MetaResult<()> {
        if !e.has_fvar() {
            return Ok(());
        }
        let ids = crate::data::util::collect_fvars::collect_fvars(
            crate::data::util::collect_fvars::inst_empty_collection_state(),
            e.clone(),
        );
        for id in ids.fvar_ids().iter() {
            if st.bail {
                return Ok(());
            }
            if st.fvar_set.contains(id) {
                continue;
            }
            let decl = m.get_fvar_decl(id)?;
            if decl_value(&decl).is_some() {
                st.bail = true;
                return Ok(());
            }
            let mut ty = decl.type_().clone();
            if ty.has_mvar() {
                ty = m.instantiate_mvars(ty);
                if ty.has_mvar() {
                    st.bail = true;
                    return Ok(());
                }
            }
            add_fvars(m, st, &ty)?;
            if st.bail {
                return Ok(());
            }
            let abstracted =
                slean_leanobj::abstract_::abstract_(&ty, &LArray::from_vec(st.idx2fvar.clone()));
            st.fvar_set = std::mem::replace(&mut st.fvar_set, PersistentHashSetExt::empty())
                .insert(id.clone());
            st.types.push(abstracted);
            st.idx2fvar.push(Expr::fvar(id.clone()));
        }
        Ok(())
    }

    /// `SynthNorm.normalizeType? type`: the normalization state of the free variables of `type`
    /// (and of their types, transitively), or `none` where `addFVars` bails.
    pub fn normalize_type_q(m: &mut MetaM<'_>, ty: &Expr) -> MetaResult<Option<NormState>> {
        let mut st = NormState::default();
        add_fvars(m, &mut st, ty)?;
        Ok(if st.bail { None } else { Some(st) })
    }

    /// `SynthNorm.extendJoint? typeSt type rel`: the free variables of `type` and of the local
    /// instances `rel` normalized jointly from `typeSt` (those of `type` first, so `rel := #[]`
    /// keys `type` alone), or `none` where `addFVars` bails. A local instance that is not a free
    /// variable (a metavariable, see `LocalInstance.fvar`) bails: the key only covers the types of
    /// free variables.
    pub fn extend_joint_q(
        m: &mut MetaM<'_>,
        type_st: &NormState,
        ty: &Expr,
        rel: &[LocalInstance],
    ) -> MetaResult<Option<SynthNormContext>> {
        let mut st = type_st.clone();
        for li in rel {
            if st.bail {
                break;
            }
            if li.fvar().is_fvar() {
                add_fvars(m, &mut st, li.fvar())?;
            } else {
                st.bail = true;
            }
        }
        if st.bail {
            return Ok(None);
        }
        let idx2fvar = LArray::from_vec(st.idx2fvar);
        let canon: Vec<LocalInstance> = rel
            .iter()
            .map(|li| {
                li.clone()
                    .with_fvar(slean_leanobj::abstract_::abstract_(li.fvar(), &idx2fvar))
            })
            .collect();
        Ok(Some(SynthNormContext::mk(
            slean_leanobj::abstract_::abstract_(ty, &idx2fvar),
            LArray::from_vec(canon),
            LArray::from_vec(st.types),
            idx2fvar,
        )))
    }

    /// `findRelevantResult? baseKey typeSt type localInsts`: an entry for `baseKey` (the query keyed
    /// by its type alone) whose relevant local instances match the current context's, with the
    /// joint normalization of the current context its result is abstracted against. Entries for
    /// different contexts mostly share their classes: the context is normalized once per class set.
    pub fn find_relevant_result_q(
        m: &mut MetaM<'_>,
        base_key: &SynthInstanceCacheKey,
        type_st: &NormState,
        ty: &Expr,
        local_insts: &LArray<LocalInstance>,
    ) -> MetaResult<Option<(SynthInstanceSharedEntry, SynthNormContext)>> {
        let opts = m.options().clone();
        let env = m.env();
        let transient = m.with_state(|s| s.cache().synth_instance().clone());
        let persistent = crate::meta::cache_keys::environment_synth_cache(&env);
        let mut candidates: Vec<SynthInstanceSharedEntry> = Vec::new();
        for c in [&transient, &persistent] {
            if let Some(es) = c.shared().find(base_key) {
                candidates.extend(es.iter().cloned());
            }
        }
        let mut ctxs: Vec<(LArray<Name>, Option<SynthNormContext>)> = Vec::new();
        for e in candidates {
            let rel = e.relevant().clone();
            let deps = e.to_synth_instance_cache_entry().deps();
            if !(valid_option_accesses(&opts, deps) && valid_env_deps(&env, deps)) {
                continue;
            }
            let ctx = match ctxs.iter().find(|(c, _)| same_names(c, rel.classes())) {
                Some((_, ctx)) => ctx.clone(),
                None => {
                    let rel_insts: Vec<LocalInstance> = local_insts
                        .iter()
                        .filter(|li| rel.classes().iter().any(|c| c == li.class_name()))
                        .cloned()
                        .collect();
                    let ctx = extend_joint_q(m, type_st, ty, &rel_insts)?;
                    ctxs.push((rel.classes().clone(), ctx.clone()));
                    ctx
                }
            };
            let Some(ctx) = ctx else { continue };
            if local_insts_beq(ctx.canon_local_insts(), rel.canon_local_insts())
                && exprs_beq(ctx.fvar_types(), rel.fvar_types())
            {
                return Ok(Some((e, ctx)));
            }
        }
        Ok(None)
    }

    fn closed_abst(r: &AbstractMVarsResult) -> bool {
        r.mvars().len() == 0 && r.param_names().len() == 0
    }

    /// `cacheValue? kind abstResult? result?`: a closed result of a query without output
    /// metavariables is stored as an empty `AbstractMVarsResult` around the result.
    pub fn cache_value_q(
        kind: u8,
        abst: &lean_types::Option<AbstractMVarsResult>,
        result: lean_types::Option<Expr>,
    ) -> lean_types::Option<AbstractMVarsResult> {
        let Some(a) = abst.get() else {
            return lean_types::Option::none();
        };
        if closed_abst(a)
            && (kind == PreprocessKind::NoMVars as u8
                || kind == PreprocessKind::MvarsNoOutputParams as u8)
        {
            lean_types::Option::from_option(
                result
                    .get()
                    .map(|r| AbstractMVarsResult::mk(LArray::new(), LArray::new(), r.clone())),
            )
        } else {
            lean_types::Option::some(a.clone())
        }
    }

    /// `entryDeps log`: the dependencies stored with an entry, with sorted option names and `base`
    /// restricted to them (equal logs then record the same lookups with the same answers, and an
    /// entry does not keep the full options alive).
    fn entry_deps(log: &RecordedDeps) -> RecordedDeps {
        let mut names: Vec<Name> = log.options().iter().cloned().collect();
        sort_quick_lt(&mut names);
        let mut base = crate::data::data::options::get_empty(Obj::boxed(0));
        for n in &names {
            if let Some(v) = crate::data::data::options::find_q(log.base(), n).get() {
                base = crate::data::data::options::insert(base, n.clone(), v.clone());
            }
        }
        log.clone()
            .with_options(LArray::from_vec(names))
            .with_base(base)
    }

    /// `cacheResult cacheKey log kind abstResult? result?`: the result under the raw key. Only
    /// context-free entries are persisted: a raw key with local instances or free variables cannot
    /// recur in a later command (and a restarted name generator would make a `FVarId` another
    /// variable); results with metavariables only hold in the metavariable context that made them.
    pub fn cache_result(
        m: &mut MetaM<'_>,
        cache_key: SynthInstanceCacheKey,
        log: &RecordedDeps,
        kind: u8,
        abst: &lean_types::Option<AbstractMVarsResult>,
        result: lean_types::Option<Expr>,
    ) -> MetaResult<()> {
        let value = cache_value_q(kind, abst, result);
        let persist = kind == PreprocessKind::NoMVars as u8
            && cache_key.local_insts().len() == 0
            && !cache_key.r#type().has_fvar()
            && value
                .get()
                .is_none_or(|r| closed_abst(r) && !r.expr().has_fvar());
        let entry = SynthInstanceCacheEntry::mk(entry_deps(log), value);
        modify_synth_cache(m, persist, |c| {
            insert_raw(c, cache_key.clone(), entry.clone())
        });
        Ok(())
    }

    /// `cacheRelevantResult baseKey typeSt type localInsts log kind abstResult? result?`: the
    /// result under `baseKey` (the query keyed by its type alone), for contexts whose local
    /// instances of the classes the search consulted agree with the current ones. A result
    /// mentioning other free variables is not determined by the key and is not stored.
    #[allow(clippy::too_many_arguments)]
    pub fn cache_relevant_result(
        m: &mut MetaM<'_>,
        base_key: SynthInstanceCacheKey,
        type_st: &NormState,
        ty: &Expr,
        local_insts: &LArray<LocalInstance>,
        log: &RecordedDeps,
        kind: u8,
        abst: &lean_types::Option<AbstractMVarsResult>,
        result: lean_types::Option<Expr>,
    ) -> MetaResult<()> {
        let classes = log.local_inst_classes().clone();
        let rel: Vec<LocalInstance> = local_insts
            .iter()
            .filter(|li| classes.iter().any(|c| c == li.class_name()))
            .cloned()
            .collect();
        let Some(ctx) = extend_joint_q(m, type_st, ty, &rel)? else {
            return Ok(());
        };
        let value =
            lean_types::Option::from_option(cache_value_q(kind, abst, result).get().map(|r| {
                r.clone().with_expr(slean_leanobj::abstract_::abstract_(
                    r.expr(),
                    ctx.idx2fvar(),
                ))
            }));
        if value.get().is_some_and(|r| r.expr().has_fvar()) {
            return Ok(());
        }
        let closed = value.get().is_none_or(closed_abst);
        let relevant = SynthInstanceRelevantLocalInsts::mk(
            classes,
            ctx.canon_local_insts().clone(),
            ctx.fvar_types().clone(),
        );
        let entry = SynthInstanceSharedEntry::mk(
            SynthInstanceCacheEntry::mk(entry_deps(log), value),
            relevant,
        );
        modify_synth_cache(m, closed, |c| {
            insert_shared(c, base_key.clone(), entry.clone())
        });
        Ok(())
    }

    /// [`insert_raw`], for the native engine's nested resolutions.
    pub(crate) fn insert_entry(
        c: SynthInstanceCache,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) -> SynthInstanceCache {
        insert_raw(c, key, entry)
    }

    pub(crate) fn insert_cache_entry(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
        persist: bool,
    ) -> MetaResult<()> {
        modify_synth_cache(m, persist, |c| insert_raw(c, key.clone(), entry.clone()));
        Ok(())
    }

    pub(crate) fn find_entry(
        transient: &SynthInstanceCache,
        env: &Environment,
        opts: &Options,
        key: &SynthInstanceCacheKey,
    ) -> Option<SynthInstanceCacheEntry> {
        let find = |c: &SynthInstanceCache| -> Option<SynthInstanceCacheEntry> {
            c.raw()
                .find(key)?
                .iter()
                .find(|e| valid_option_accesses(opts, e.deps()) && valid_env_deps(env, e.deps()))
                .cloned()
        };
        find(transient).or_else(|| find(&crate::meta::cache_keys::environment_synth_cache(env)))
    }

    pub(crate) fn cache_entries_of(
        log: RecordedDeps,
        raw: Option<(
            SynthInstanceCacheKey,
            lean_types::Option<AbstractMVarsResult>,
        )>,
        norm: Option<(
            SynthInstanceCacheKey,
            lean_types::Option<AbstractMVarsResult>,
        )>,
        kind: u8,
    ) -> Vec<(SynthInstanceCacheKey, SynthInstanceCacheEntry, bool)> {
        let mut out = Vec::with_capacity(2);
        let deps = entry_deps(&log);
        let closed = |v: &lean_types::Option<AbstractMVarsResult>| match v.get() {
            None => true,
            Some(r) => closed_abst(r) && !r.expr().has_fvar(),
        };
        match norm {
            Some((cache_key, value)) => {
                if let Some((raw_key, raw_value)) = raw {
                    out.push((
                        raw_key,
                        SynthInstanceCacheEntry::mk(deps.clone(), raw_value),
                        false,
                    ));
                }
                if !value.get().is_some_and(|r| r.expr().has_fvar()) {
                    let persist = closed(&value);
                    out.push((cache_key, SynthInstanceCacheEntry::mk(deps, value), persist));
                }
            }
            None => {
                if let Some((cache_key, value)) = raw {
                    let persist = kind == PreprocessKind::NoMVars as u8
                        && cache_key.local_insts().len() == 0
                        && !cache_key.r#type().has_fvar()
                        && closed(&value);
                    out.push((cache_key, SynthInstanceCacheEntry::mk(deps, value), persist));
                }
            }
        }
        out
    }

    /// `names.qsort Name.quickLt`: the recorded names are distinct and `Name.quickLt` orders distinct
    /// names totally, so any sort gives Lean's order.
    fn sort_quick_lt(names: &mut [Name]) {
        names.sort_by(|a, b| {
            if crate::data::data::name::quick_lt(a, b) {
                std::cmp::Ordering::Less
            } else if crate::data::data::name::quick_lt(b, a) {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        });
    }
}

/// `panicCacheHitDiffers msg` (private, `@[noinline]`, SynthInstance.lean:1253): `panic! msg` in
/// `BaseIO`, Lean's panic message at the declaration and position the compiled code names.
fn panic_cache_hit_differs(msg: &str) {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at _private.Lean.Meta.SynthInstance.0.Lean.Meta.panicCacheHitDiffers Lean.Meta.SynthInstance:1254:9: {msg}"
    );
    let _: lean_obj::Nat = lean_types::externs::init::prelude::panic_core(
        &lean_types::init::prelude::Inhabited::mk(lean_obj::Nat::small(0)),
        LString::new(&text),
    );
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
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
        pap fn p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM___lam__0___boxed" / 2;
        pap fn p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_1_0() -> lean_obj::closure::Closure = "l_Lean_Meta_SynthInstance_MkTableKey_instMonadMCtxM___lam__1" / 2;
        pap fn p_l_statet_bind_7(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj, a6: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_bind" / 8;
        pap fn p_l_statet_get_3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::closure::Closure = "l_StateT_get" / 4;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM", module = "Lean.Meta.SynthInstance")] pub c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm "Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM" = {
        let v1132_x_1 = obj(p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_1_0());
        let v1131_x_1 = obj(p_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_lam_0_boxed_0());
        let v1130_x_1 = c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11();
        let v1131_x_2 = obj(p_l_statet_get_3(boxed(0), boxed(0), v1130_x_1.clone()));
        let v1131_x_3 = c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11();
        let v1132_x_2 = obj(p_l_statet_bind_7(boxed(0), boxed(0), v1131_x_3.clone(), boxed(0), boxed(0), v1131_x_2.clone(), v1131_x_1.clone()));
        ctor(0, [v1132_x_2.clone(), v1132_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_meta_synthinstance_mktablekey_instmonadmctxm_closed_11 "Lean.Meta.SynthInstance.MkTableKey.instMonadMCtxM._closed_11" = {
        let x_1 = obj(p_l_id_instmonad_lam_6_0());
        let v1129_x_1 = obj(p_l_id_instmonad_lam_5_boxed_0());
        let v1129_x_2 = obj(p_l_id_instmonad_lam_4_boxed_0());
        let v1129_x_3 = obj(p_l_id_instmonad_lam_3_0());
        let v1129_x_4 = obj(p_l_id_instmonad_lam_2_boxed_0());
        let v1140_x_1 = obj(p_l_id_instmonad_lam_1_boxed_0());
        let v1140_x_2 = obj(p_l_id_instmonad_lam_0_0());
        let v1129_x_5 = ctor(0, [v1140_x_2.clone(), v1140_x_1.clone()], 0).finish();
        let x_2 = ctor(0, [v1129_x_5.clone(), v1129_x_4.clone(), v1129_x_3.clone(), v1129_x_2.clone(), v1129_x_1.clone()], 0).finish();
        ctor(0, [x_2.clone(), x_1.clone()], 0).finish()
    } }
}
