//! Port of `src/Lean/Meta/SynthInstance.lean` (Lean v4.36.0, Leonardo de Moura and Daniel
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
use std::collections::HashMap;

use lean_types::lean::meta::basic::SynthInstanceCacheEntry;
use lean_types::lean::meta::synth_instance::SynthNormContext;

use crate::core::rt::core_m::{CoreM, CoreOps};
use crate::core::rt::imports as core_lean;
use crate::core::rt::message::{MessageData, indent_expr};
use crate::core::rt::trace::{TraceM, add_trace, is_tracing_enabled_for};
use crate::core::rt::views::*;
use crate::m;

crate::static_name! {
    N_TC = "_tc";
    C_SYNTH = "Meta.synthInstance";
    C_CACHE = "Meta.synthInstance.cache";
    C_SYNTH_PENDING = "Meta.synthPending";
}

/// `SynthInstance.getMaxHeartbeats opts`.
pub fn get_max_heartbeats(opts: &Options) -> Nat {
    get_max_heartbeats_ported(opts)
}

/// `SynthInstance.getMaxHeartbeats opts`: `synthInstance.maxHeartbeats.get opts * 1000`, the
/// option read as `KVMap.get` does (`ofNat` values only, else the default). Its export; the Rust
/// callers move to it when its batch switches on.
pub fn get_max_heartbeats_ported(opts: &Options) -> Nat {
    use lean_types::lean::data::options::OptionApi as _;
    let opt = crate::lean_globals::lean::meta::synth_instance::MAX_HEARTBEATS.get();
    let v = match crate::core::rt::imports::options_find(opts, opt.name()).get() {
        Some(dv) => match dv.view() {
            DataValueView::OfNat { v } => v.clone(),
            _ => opt.def_value().clone(),
        },
        None => opt.def_value().clone(),
    };
    v.mul(&Nat::small(1000))
}

/// `Name.mkNum `_tc i`.
fn tc_name(i: usize) -> Name {
    Name::num(N_TC.get().clone(), Nat::small(i))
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

struct TableKey<'m> {
    next_idx: usize,
    /// The nodes with metavariables `normExpr` visited (spec 001 FR5: see `mk_table_key`).
    visits: usize,
    lmap: HashMap<LevelMVarId, Level>,
    emap: HashMap<MVarId, Expr>,
    mctx: &'m MetavarContext,
}

impl TableKey<'_> {
    fn norm_level(&mut self, u: &Level) -> Level {
        if !u.has_mvar() {
            return u.clone();
        }
        match u.view() {
            LevelView::Succ { a0 } => {
                let v = self.norm_level(a0);
                u.update_succ(v)
            }
            LevelView::Max { a0, a1 } => {
                let (a, b) = (self.norm_level(a0), self.norm_level(a1));
                u.update_max(a, b)
            }
            LevelView::Imax { a0, a1 } => {
                let (a, b) = (self.norm_level(a0), self.norm_level(a1));
                u.update_imax(a, b)
            }
            LevelView::Mvar { a0 } => {
                let depth = lean::metavar_context_get_level_depth(self.mctx, a0.clone());
                if &depth != self.mctx.depth() {
                    return u.clone();
                }
                if let Some(u2) = self.lmap.get(a0) {
                    return u2.clone();
                }
                let u2 = Level::param(tc_name(self.next_idx));
                self.next_idx += 1;
                self.lmap.insert(a0.clone(), u2.clone());
                u2
            }
            _ => u.clone(),
        }
    }

    fn is_assignable(&self, id: &MVarId) -> bool {
        let decl = lean::metavar_context_get_decl(self.mctx, id.clone());
        decl.depth() == self.mctx.depth()
    }

    fn norm_expr(&mut self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        self.visits += 1;
        match e.view() {
            ExprView::Const { us, .. } => {
                let ls: Vec<Level> = us.iter().map(|u| self.norm_level(u)).collect();
                e.update_const(List::from_vec(ls))
            }
            ExprView::Sort { u } => {
                let u = self.norm_level(u);
                e.update_sort(u)
            }
            ExprView::App { r#fn, arg } => {
                let (f, a) = (self.norm_expr(r#fn), self.norm_expr(arg));
                e.update_app(f, a)
            }
            ExprView::LetE {
                r#type,
                value,
                body,
                ..
            } => {
                let (t, v, b) = (
                    self.norm_expr(r#type),
                    self.norm_expr(value),
                    self.norm_expr(body),
                );
                e.update_let(t, v, b)
            }
            ExprView::ForallE {
                binder_type, body, ..
            } => {
                let (d, b) = (self.norm_expr(binder_type), self.norm_expr(body));
                e.update_forall(d, b)
            }
            ExprView::Lam {
                binder_type, body, ..
            } => {
                let (d, b) = (self.norm_expr(binder_type), self.norm_expr(body));
                e.update_lambda(d, b)
            }
            ExprView::Mdata { expr, .. } => {
                let b = self.norm_expr(expr);
                e.update_mdata(b)
            }
            ExprView::Proj { r#struct, .. } => {
                let b = self.norm_expr(r#struct);
                e.update_proj(b)
            }
            ExprView::Mvar { mvar_id } => {
                if !self.is_assignable(mvar_id) {
                    return e.clone();
                }
                if let Some(e2) = self.emap.get(mvar_id) {
                    return e2.clone();
                }
                let e2 = Expr::fvar(FVarId::mk(tc_name(self.next_idx)));
                self.next_idx += 1;
                self.emap.insert(mvar_id.clone(), e2.clone());
                e2
            }
            _ => e.clone(),
        }
    }
}

/// `Instance`: a candidate and the order of its instance-implicit arguments.
#[derive(Clone)]
pub struct Instance {
    pub val: Expr,
    pub synth_order: LArray<Nat>,
}

/// `getInstances type`: the global and local instances that may unify with `type`, in the
/// order they are tried last first.
pub fn get_instances(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Vec<Instance>> {
    // spec 036 FR4: held on v4.37 (`Instances` layout changed): Rust callers reach the compiled original.

    let local_instances = m.local_instances().clone();
    m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
        let Some(class_name) = m.is_class(ty.clone())? else {
            return throw_error(m, m!("type class instance expected", indent_expr(&ty)));
        };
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
                    let mut ls = Vec::new();
                    for _ in us.iter() {
                        ls.push(m.mk_fresh_level_mvar()?);
                    }
                    out.push(Instance {
                        val: val.update_const(List::from_vec(ls)),
                        synth_order: e.synth_order().clone(),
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
                });
            }
        }
        let cls = crate::data::data::options::name("Meta.synthInstance.instances");
        let cls = &cls;
        trace_m(m, cls, |_| {
            let vals: Vec<Expr> = out.iter().map(|i| i.val.clone()).collect();
            message::of_array_expr(&expr_array(&vals))
        })?;
        Ok(out)
    })
}

/// Reports a heartbeat timeout or cancellation hit inside native `SynthInstance` with Lean's
/// exact `"failed to synthesize"` runtime error wrapper (spec 023 FR39).
fn throw_synth_stop(
    m: &mut MetaM<'_>,
    ty: &Expr,
    stop: crate::meta::whnf_shadow::synth_shadow::SynthStop,
) -> MetaResult<Option<AbstractMVarsResult>> {
    use crate::meta::whnf_shadow::synth_shadow::SynthStop;
    let res: MetaResult<()> = match stop {
        SynthStop::Interrupted => m.inner_mut().check_interrupted(),
        SynthStop::SynthHeartbeats => {
            let max_hb = get_max_heartbeats(m.options());
            let opt_name = lean::synth_instance_max_heartbeats_name();
            let hb = core_lean::get_num_heartbeats();
            let init = Nat::from_u64(
                hb.to_u64()
                    .unwrap_or(0)
                    .saturating_sub(max_hb.to_u64().unwrap_or(0).saturating_add(1)),
            );
            let ctx = m.inner().ctx();
            let cold = crate::core::rt::core_m::copy_of(ctx.to_cold()).with_init_heartbeats(init);
            let cctx = crate::core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
            m.with_inner(
                |c| c.rebind(&cctx),
                |m| {
                    core_lean::core_check_max_heartbeats_core(
                        m.inner_mut(),
                        "typeclass",
                        &opt_name,
                        &max_hb,
                    )
                },
            )
        }
        SynthStop::CoreHeartbeats => {
            let core_max = m.inner().ctx().to_cold().max_heartbeats().clone();
            let opt_name = Name::str(Name::anonymous(), lean_obj::LString::new("maxHeartbeats"));
            core_lean::core_check_max_heartbeats_core(m.inner_mut(), "", &opt_name, &core_max)
        }
    };
    match res {
        Ok(()) => Ok(None),
        Err(ex) if ex.is_runtime() => {
            let diag = lean::use_diagnostic_msg();
            let exm = core_lean::exception_to_message_data(ex);
            throw_error(
                m,
                m!("failed to synthesize", indent_expr(ty), "\n", exm, diag),
            )
        }
        Err(ex) => Err(ex),
    }
}

// ---------------------------------------------------------------------------------------------
// The entry points: `synthInstanceCore?` (preprocessing, the cache with its recorded
// dependencies, the search) and its wrappers. The cache helpers run Lean's compiled code.

/// `getRecordedOption opt` for a `Nat` option.
pub fn get_recorded_option_nat(
    c: &mut CoreM<'_>,
    name: &Name,
    default: usize,
) -> MetaResult<usize> {
    let raw = get_recorded_option_raw(c, name)?;
    Ok(match raw.get().map(|v| v.view()) {
        Some(DataValueView::OfNat { v }) => v.to_small().unwrap_or(usize::MAX),
        _ => default,
    })
}

/// The raw lookup of `getRecordedOption` (Lean/CoreM.lean), with its `recordOptionAccess`.
pub(crate) fn get_recorded_option_raw(
    c: &mut CoreM<'_>,
    name: &Name,
) -> MetaResult<lean_types::Option<DataValue>> {
    let raw = core_lean::options_find(c.options(), name);
    lean::record_option_access(c, name.clone(), &raw)?;
    Ok(raw)
}

/// `synthInstanceCore? type maxResultSize?`.
pub fn synth_instance_core(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<usize>,
) -> MetaResult<Option<Expr>> {
    synth_instance_core_v436(m, ty, max_result_size)
}

/// `toMessageData (o : Option Expr)`: `<not-available>` for `none`.
fn opt_expr_message(o: &Option<Expr>) -> MessageData {
    match o {
        None => message::of_str("<not-available>"),
        Some(e) => message::of_expr(e),
    }
}

/// The v4.36 port of `synthInstanceCore?` ([`synth_instance_core`] up to v4.36).
fn synth_instance_core_v436(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<usize>,
) -> MetaResult<Option<Expr>> {
    let max_result_size = match max_result_size {
        Some(n) => n,
        None => {
            let (name, default) = lean::synth_instance_max_size_option();
            get_recorded_option_nat(m.inner_mut(), &name, default)?
        }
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
    max_result_size: usize,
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
                        synth_instance_search(m, ty.clone(), max_result_size, parent_recording)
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
fn query_config(m: &MetaM<'_>) -> lean_types::lean::meta::basic::Config {
    lean::synth_instance_config()
}

fn synth_instance_search(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: usize,
    parent_recording: bool,
) -> MetaResult<Option<Expr>> {
    let local_insts = m.local_instances().clone();
    let ty = m.instantiate_mvars(ty);
    let pre = cache::preprocess(m, ty)?;
    let ty = pre.r#type().clone();
    let cache_key_type = pre.cache_key_type().clone();
    let kind = pre.kind();
    let _ = parent_recording;

    {
        lean::record_ext_gen_access(m.inner_mut(), lean::instance_extension_env_extension())?;
        let tracing = is_tracing_enabled_for(m.inner(), C_SYNTH.get());
        let exporting = m.env().is_exporting();
        let raw_key = SynthInstanceCacheKey::mk(
            local_insts.clone(),
            cache_key_type.clone(),
            m.ctx().synth_pending_depth().clone(),
            Nat::small(max_result_size),
            m.inner().ctx().option_flags(),
            tracing,
            exporting,
            LArray::new(),
        );
        let run_search = |m: &mut MetaM<'_>| -> MetaResult<Option<AbstractMVarsResult>> {
            m.with_new_mctx_depth(true, |m| {
                let t = if kind == PreprocessKind::MvarsNoOutputParams {
                    ty.clone()
                } else {
                    cache::preprocess_out_param(m, ty.clone())?
                };
                // Native type class resolution (spec 023 FR83, spec 006 FR11): the old Obj
                // search engine is deleted; every resolution runs natively on slean-meta-arena.
                use crate::meta::whnf_shadow::synth_shadow::{Native, native_main};
                let before = m.mctx();
                let ngen = m.inner().with_state(|s| s.ngen().clone());
                match native_main(m, &raw_key, &ty, &t, max_result_size, before, ngen)? {
                    Native::Answer(res) => Ok(res),
                    Native::Stuck => crate::meta::basic_misc::throw_is_def_eq_stuck(),
                    Native::Stop(stop) => throw_synth_stop(m, &t, stop),
                    // spec 023 FR34: Lean's own `getInstances` throws it, with its message.
                    Native::NotAClass => get_instances(m, t.clone()).map(|_| None),
                    // spec 023 FR34: `getUnfoldableConst?`'s exception, where the search met
                    // the constant.
                    Native::UnknownConstant(n) => {
                        crate::core::rt::monad_env::throw_unknown_constant(m, n)
                    }
                }
            })
        };
        let raw_entry = cache::find_cached_result_q(m, raw_key.clone())?;
        // spec 023 FR84: a query with metavariables is normalized without them, unless a trace
        // option or diagnostics are on (what they print counts Lean's searches, and the names they
        // take; the native engine answers none then either); `mkey` reads an answer back and keys
        // one.
        let lean_only = {
            use lean_types::lean::data::options::OptionsApi as _;
            m.inner().options().has_trace() || m.inner().is_diagnostics_enabled()
        };
        let mut mkey: Option<cache::MVarKey> = None;
        let norm: lean_types::Option<SynthNormContext> = if raw_entry.get().is_some() {
            lean_types::Option::none()
        } else if kind == PreprocessKind::NoMVars {
            cache::normalize_context_q(m, cache_key_type.clone(), local_insts.clone())?
        } else if kind == PreprocessKind::MvarsNoOutputParams && !lean_only {
            match cache::normalize_mvars_q(m, &cache_key_type, &local_insts)? {
                Some((c, k)) => {
                    mkey = Some(k);
                    lean_types::Option::some(c)
                }
                None => lean_types::Option::none(),
            }
        } else {
            lean_types::Option::none()
        };
        let cache_key = match norm.get() {
            None => raw_key.clone(),
            Some(c) => raw_key
                .clone()
                .with_local_insts(c.canon_local_insts().clone())
                .with_type(c.norm_type().clone())
                .with_norm_f_var_types(c.fvar_types().clone()),
        };
        let entry: Option<SynthInstanceCacheEntry> = match norm.get() {
            None => raw_entry.get().cloned(),
            Some(c) => match cache::find_cached_result_q(m, cache_key.clone())?.get() {
                None => None,
                Some(e) => {
                    let res2 = match e.result_q().get() {
                        None => lean_types::Option::none(),
                        Some(r) => {
                            let ex = match &mkey {
                                Some(k) => k.read(r.expr()),
                                None => lean::expr_instantiate_rev(r.expr(), c.idx2fvar()),
                            };
                            lean_types::Option::some(r.clone().with_expr(ex))
                        }
                    };
                    let entry2 = SynthInstanceCacheEntry::mk(e.deps().clone(), res2);
                    cache::insert_cache_entry(m, raw_key.clone(), entry2.clone(), false)?;
                    Some(entry2)
                }
            },
        };
        if let Some(entry) = entry {
            trace_m(m, C_CACHE.get(), |_| m!("cached: ", ty))?;
            if parent_recording {
                let deps = entry.deps().clone();
                m.inner_mut().state().update(|s| {
                    let merged = cache::merge_into(&deps, s.recorded_deps().clone());
                    s.with_recorded_deps(merged)
                });
            }
            // spec 023 FR84: a search that ended stuck ends stuck again.
            if entry.result_q().get().is_some_and(cache::is_stuck_value) {
                return crate::meta::basic_misc::throw_is_def_eq_stuck();
            }
            check_hit(m, &ty, kind, entry.result_q(), &run_search)?;
            let result =
                cache::apply_cached_abstract_result_q(m, ty.clone(), entry.result_q().clone())?;
            let result: Option<Expr> = result.get().cloned();
            trace_m(m, C_SYNTH.get(), |_| {
                m!("result ", opt_expr_message(&result), " (cached)")
            })?;
            return Ok(result);
        }
        if crate::meta::xdecl_census::on() {
            let reason = cache::miss_reason(m, &raw_key, norm.get().map(|_| &cache_key));
            crate::meta::xdecl_census::record_miss(reason);
        }
        trace_m(m, C_CACHE.get(), |_| m!("new: ", ty))?;
        let census_t = crate::meta::xdecl_census::on().then(std::time::Instant::now);
        // Measurement only (Area #3 piece 1, shadow mode): would a replay of the last search
        // under this context-free key be valid now, and would it be faithful?
        let replay_eligible = crate::meta::xdecl_census::on()
            && !lean_only
            && (norm.get().is_some()
                || (local_insts.len() == 0
                    && !cache_key_type.has_fvar()
                    && !cache_key_type.has_expr_mvar()
                    && !cache_key_type.has_level_mvar()));
        let verdict = if replay_eligible {
            cache::replay_shadow::validate(m, &cache_key)
        } else {
            None
        };
        let ngen0 = m.inner().with_state(|s| s.ngen().idx().clone());
        let hb0 = slean_leanobj::abi::heartbeats();
        if replay_eligible {
            crate::meta::whnf_shadow::synth_shadow::REPLAY_EVENTS
                .with(|r| *r.borrow_mut() = Some(Vec::new()));
        }
        let searched = run_search(m);
        if replay_eligible {
            let events = crate::meta::whnf_shadow::synth_shadow::REPLAY_EVENTS
                .with(|r| r.borrow_mut().take())
                .unwrap_or_default();
            let ngen1 = m.inner().with_state(|s| s.ngen().idx().clone());
            let hb1 = slean_leanobj::abi::heartbeats();
            let ns = census_t.map_or(0, |t| t.elapsed().as_nanos() as u64);
            // `Some(None)`: stuck; `None`: not recordable (another exception, or an answer the key
            // cannot carry over).
            let mctx_now = m.mctx();
            let result: Option<Option<Option<AbstractMVarsResult>>> = match &searched {
                Ok(None) => Some(Some(None)),
                Ok(Some(r)) => match (norm.get(), &mkey) {
                    (Some(_), Some(k)) => k
                        .key(mctx_now.clone(), r.expr())
                        .map(|e| Some(Some(r.clone().with_expr(e)))),
                    (Some(c), None) => {
                        let e = slean_leanobj::abstract_::abstract_(r.expr(), c.idx2fvar());
                        (!e.has_fvar()).then(|| Some(Some(r.clone().with_expr(e))))
                    }
                    (None, _) => Some(Some(Some(r.clone()))),
                },
                Err(e) if crate::meta::whnf_shadow::synth_shadow::is_lean_stuck(e) => Some(None),
                Err(_) => None,
            };
            match result {
                None => {
                    cache::replay_shadow::forget(&cache_key);
                    crate::meta::xdecl_census::record("replay/unrecordable", 0, 0, false, ns);
                }
                Some(result) => {
                    let deps = m.inner().with_state(|s| s.recorded_deps().clone());
                    let entry = cache::replay_shadow::Entry {
                        events,
                        ngen_delta: ngen1
                            .to_u64()
                            .unwrap_or(0)
                            .saturating_sub(ngen0.to_u64().unwrap_or(0)),
                        hb_delta: hb1.saturating_sub(hb0),
                        result,
                        deps,
                    };
                    cache::replay_shadow::judge_and_store(cache_key.clone(), verdict, entry, ns);
                }
            }
        }
        if let Some(t0) = census_t {
            use lean_types::lean::metavar_context::LocalInstanceApi as _;
            let lctx = m.lctx().clone();
            let insts: Vec<Expr> = local_insts.iter().map(|li| li.fvar().clone()).collect();
            let mut exprs: Vec<&Expr> = vec![&cache_key_type];
            exprs.extend(insts.iter());
            let (exact, shape, closed) = crate::meta::xdecl_census::keys(65, &exprs, 0, &lctx);
            let class: &'static str = match (kind, norm.get().is_some(), local_insts.len() == 0) {
                (PreprocessKind::NoMVars, true, _) => "synth_miss/NoMVars/norm",
                (PreprocessKind::NoMVars, false, true) => "synth_miss/NoMVars/closed",
                (PreprocessKind::NoMVars, false, false) => "synth_miss/NoMVars/locals",
                (PreprocessKind::MvarsNoOutputParams, true, _) => "synth_miss/MVarsNoOut/norm",
                (PreprocessKind::MvarsNoOutputParams, false, _) => "synth_miss/MVarsNoOut/raw",
                _ => "synth_miss/MVarsOut",
            };
            let env_id = m.inner().with_state(|s| s.env().as_obj().addr());
            crate::meta::xdecl_census::record_env(
                class,
                exact,
                shape,
                closed,
                t0.elapsed().as_nanos() as u64,
                env_id,
            );
        }
        // spec 023 FR84: a search that ended stuck, kept under the query's key without its
        // metavariables (persisted with the answers: it holds nothing of the query's).
        if let (Err(e), Some(_)) = (&searched, &mkey)
            && norm.get().is_some()
            && crate::meta::whnf_shadow::synth_shadow::is_lean_stuck(e)
        {
            let log = m.inner().with_state(|s| s.recorded_deps().clone());
            let value = lean_types::Option::some(cache::stuck_value());
            for (key, entry, persist) in
                cache::cache_entries_of(log, None, Some((cache_key.clone(), value)), kind as u8)
            {
                cache::insert_cache_entry(m, key, entry, persist)?;
            }
        }
        let abst = lean_types::Option::from_option(searched?);
        let result = cache::apply_abstract_result_q(m, ty.clone(), abst.clone())?;
        let result_opt: Option<Expr> = result.get().cloned();
        trace_m(m, C_SYNTH.get(), |_| {
            m!("result ", opt_expr_message(&result_opt))
        })?;
        let log = m.inner().with_state(|s| s.recorded_deps().clone());
        let mctx = m.mctx();
        let keyer = mkey
            .as_ref()
            .map(|k| move |v: &Expr| k.key(mctx.clone(), v));
        cache::cache_result(
            m,
            cache_key,
            raw_key,
            &norm,
            keyer.as_ref().map(|f| f as &dyn Fn(&Expr) -> Option<Expr>),
            log,
            kind as u8,
            &abst,
            result,
        )?;
        Ok(result_opt)
    }
}

/// `synthInstance? type maxResultSize?`: under `profileitM Exception "typeclass inference"`
/// (decl `type.getAppFn.constName?.getD .anonymous`) when the profiler is on.
pub fn synth_instance_opt(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: Option<usize>,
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
        synth_instance_core(m, ty.clone(), max_result_size)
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
    max_result_size: Option<usize>,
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
    max_result_size: Option<usize>,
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
    let (name, default) = core_lean::max_rec_depth_option();
    let max_rec_depth = crate::core::rt::options::get_nat(&options, &name, default);
    let ctx = m.inner().ctx().clone();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold())
        .with_options(options)
        .with_max_rec_depth(Nat::small(max_rec_depth));
    let cctx = lean_types::compat::core_ctx_with_option_flags(ctx.with_to_cold(cold), flags);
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
            let (name, default) = lean::max_synth_pending_depth_option();
            let max = get_recorded_option_nat(m.inner_mut(), &name, default)?;
            let depth = m
                .ctx()
                .synth_pending_depth()
                .to_small()
                .unwrap_or(usize::MAX);
            if depth > max {
                trace_m(m, C_SYNTH_PENDING.get(), |_| {
                    m!("too many nested synthPending invocations")
                })?;
                lean::record_synth_pending_failure(m, ty)?;
                return Ok(false);
            }
            // `withIncSynthPending`.
            let ctx = crate::core::rt::core_m::copy_of(m.ctx())
                .with_synth_pending_depth(Nat::small(depth + 1));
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
                .map(|i| lean_types::lean::meta::synth_instance::Instance::mk(i.val, i.synth_order))
                .collect(),
        ))
    }

    use super::*;
    use lean_types::lean::data::l_option::LOption as LeanLOption;

    fn max_size(o: lean_types::Option<Nat>) -> Option<usize> {
        o.get().map(|n| n.to_small().unwrap_or(usize::MAX))
    }

    /// `synthInstance? type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstance?", boxed)]
    pub fn synth_instance_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        synth_instance_opt(m, ty, max_size(max_result_size)).map(lean_types::Option::from_option)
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
            match super::try_synth_instance(m, ty, max_size(max_result_size))? {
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
        super::synth_instance(m, ty, max_size(max_result_size))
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
    use lean_types::lean::meta::basic::{SynthNormClosure, SynthNormClosureMemo};

    crate::static_name! {
        N_WILD = "__wild__";
        N_SLEAN_STUCK = "_slean_stuck";
        N_SLEAN_HOLE = "_slean_hole";
    }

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
            crate::lean_globals::lean::util::collect_f_vars::DEFAULT
                .get()
                .clone(),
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
        crate::meta::whnf_shadow::check(m, &result, |m| {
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
    pub(crate) fn valid_option_accesses_pub(opts: &Options, log: &RecordedDeps) -> bool {
        valid_option_accesses(opts, log)
    }

    pub(crate) fn valid_env_deps_pub(env: &Environment, deps: &RecordedDeps) -> bool {
        valid_env_deps(env, deps)
    }

    fn valid_option_accesses(opts: &Options, log: &RecordedDeps) -> bool {
        log.options()
            .iter()
            .all(|n| same_option(opts, log.base(), n))
    }

    /// `validEnvDeps env deps`.
    fn valid_env_deps(env: &Environment, deps: &RecordedDeps) -> bool {
        (*deps.base_tracked_gen() == lean::environment_tracked_gen(env)
            && deps.base_change_log_pos() == env.decl_change_log().size())
            || (deps
                .ext_gens()
                .iter()
                .all(|d| crate::env::environment::env_ext_get_gen_at(env, d.fst()) == *d.snd())
                && crate::env::environment::check_decl_change_log(
                    env.clone(),
                    deps.base_change_log_pos(),
                    deps.base_const_gen().clone(),
                ))
    }

    /// Measurement only (Area #3 piece 1, shadow mode): what a synth replay tier would hold for a
    /// context-free key, whether a replay would validate before a search, and whether the search
    /// then did exactly what the replay would have done.
    pub(crate) mod replay_shadow {
        use super::*;
        use crate::meta::whnf_shadow::synth_shadow::ReplayEvent;
        use lean_types::lean::meta::basic::{
            AbstractMVarsResult, AbstractMVarsResultApi as _, SynthInstanceCacheEntry,
            SynthInstanceCacheEntryApi as _, SynthInstanceCacheKey,
        };

        pub(crate) struct Entry {
            pub(crate) events: Vec<ReplayEvent>,
            pub(crate) ngen_delta: u64,
            pub(crate) hb_delta: u64,
            /// `None`: the search ended stuck.
            pub(crate) result: Option<Option<AbstractMVarsResult>>,
            pub(crate) deps: RecordedDeps,
        }

        thread_local! {
            static TIER: std::cell::RefCell<std::collections::HashMap<SynthInstanceCacheKey, Entry>> =
                std::cell::RefCell::new(std::collections::HashMap::new());
        }

        pub(crate) fn forget(key: &SynthInstanceCacheKey) {
            TIER.with(|t| t.borrow_mut().remove(key));
        }

        fn same_entry(
            a: &Option<SynthInstanceCacheEntry>,
            b: &Option<SynthInstanceCacheEntry>,
        ) -> bool {
            match (a, b) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    a.as_obj().ptr_eq(b.as_obj()) || same_result(a.result_q(), b.result_q())
                }
                _ => false,
            }
        }

        fn same_abst(a: &AbstractMVarsResult, b: &AbstractMVarsResult) -> bool {
            a.param_names().len() == b.param_names().len()
                && a.param_names()
                    .iter()
                    .zip(b.param_names().iter())
                    .all(|(x, y)| x == y)
                && a.mvars().len() == b.mvars().len()
                && a.mvars()
                    .iter()
                    .zip(b.mvars().iter())
                    .all(|(x, y)| slean_leanobj::expr_eq::expr_equal(x, y))
                && slean_leanobj::expr_eq::expr_equal(a.expr(), b.expr())
        }

        fn same_result(
            a: &lean_types::Option<AbstractMVarsResult>,
            b: &lean_types::Option<AbstractMVarsResult>,
        ) -> bool {
            match (a.get(), b.get()) {
                (None, None) => true,
                (Some(x), Some(y)) => same_abst(x, y),
                _ => false,
            }
        }

        /// `Some("valid")`: the tier holds an entry for `key` that would replay now (its recorded
        /// dependencies hold and each nested lookup finds now what it found then); another
        /// `Some`: why the entry it holds would not; `None`: it holds none.
        pub(crate) fn validate(
            m: &mut MetaM<'_>,
            key: &SynthInstanceCacheKey,
        ) -> Option<&'static str> {
            let opts = m.options().clone();
            let env = m.env();
            let mut sim = m.with_state(|s| s.cache().synth_instance().clone());
            TIER.with(|t| {
                let t = t.borrow();
                let e = t.get(key)?;
                if !super::valid_option_accesses_pub(&opts, &e.deps) {
                    return Some("replay/invalid_options");
                }
                if !super::valid_env_deps_pub(&env, &e.deps) {
                    return Some("replay/invalid_env");
                }
                let not_stuck = |x: &SynthInstanceCacheEntry| {
                    !x.result_q().get().is_some_and(super::is_stuck_value)
                };
                for ev in &e.events {
                    match ev {
                        ReplayEvent::Lookup(raw, norm, found) => {
                            let cur = raw
                                .as_ref()
                                .and_then(|k| super::find_entry(&sim, &env, &opts, k))
                                .filter(not_stuck)
                                .or_else(|| {
                                    norm.as_ref()
                                        .and_then(|k| super::find_entry(&sim, &env, &opts, k))
                                        .filter(not_stuck)
                                });
                            if !same_entry(&cur, found) {
                                return Some(match (cur.is_some(), found.is_some()) {
                                    (false, true) => "replay/invalid_hit_then_miss_now",
                                    (true, false) => "replay/invalid_miss_then_hit_now",
                                    _ => "replay/invalid_other_answer",
                                });
                            }
                        }
                        ReplayEvent::Add(k, x, _) => {
                            sim = super::insert_entry(sim.clone(), k.clone(), x.clone());
                        }
                    }
                }
                Some("valid")
            })
        }

        fn same_but_heartbeats(old: &Entry, new: &Entry) -> bool {
            if old.ngen_delta != new.ngen_delta {
                return false;
            }
            let res_eq = match (&old.result, &new.result) {
                (None, None) => true,
                (Some(None), Some(None)) => true,
                (Some(Some(a)), Some(Some(b))) => same_abst(a, b),
                _ => false,
            };
            res_eq
                && old.events.len() == new.events.len()
                && old
                    .events
                    .iter()
                    .zip(new.events.iter())
                    .all(|(a, b)| match (a, b) {
                        (ReplayEvent::Lookup(_, _, x), ReplayEvent::Lookup(_, _, y)) => {
                            x.is_some() == y.is_some()
                        }
                        (ReplayEvent::Add(_, _, p), ReplayEvent::Add(_, _, q)) => p == q,
                        _ => false,
                    })
        }

        pub(crate) fn judge_and_store(
            key: SynthInstanceCacheKey,
            verdict: Option<&'static str>,
            entry: Entry,
            ns: u64,
        ) {
            let class = TIER.with(|t| {
                let t = t.borrow();
                match (verdict, t.get(&key)) {
                    (Some("valid"), Some(old)) => {
                        if !same_but_heartbeats(old, &entry) {
                            if old.ngen_delta != entry.ngen_delta {
                                "replay/valid_UNFAITHFUL_ngen"
                            } else {
                                "replay/valid_UNFAITHFUL_other"
                            }
                        } else if old.hb_delta == entry.hb_delta {
                            "replay/valid_faithful"
                        } else if entry.hb_delta < old.hb_delta {
                            "replay/valid_hb_now_lower"
                        } else {
                            "replay/valid_hb_now_higher"
                        }
                    }
                    (Some(r), _) if r != "valid" => r,
                    _ => "replay/first",
                }
            });
            crate::meta::xdecl_census::record(class, 0, 0, false, ns);
            TIER.with(|t| {
                t.borrow_mut().insert(key, entry);
            });
        }
    }

    /// Measurement only: why a query missed both tiers.
    pub fn miss_reason(
        m: &mut MetaM<'_>,
        raw: &SynthInstanceCacheKey,
        norm: Option<&SynthInstanceCacheKey>,
    ) -> &'static str {
        let opts = m.options().clone();
        let env = m.env();
        let transient = m.with_state(|s| s.cache().synth_instance().clone());
        let persistent = crate::meta::cache_keys::exports::environment_synth_cache(&env);
        let (mut seen, mut opt_bad, mut ext_bad, mut log_bad) = (false, false, false, false);
        for key in [Some(raw), norm].into_iter().flatten() {
            for c in [&transient, &persistent] {
                if let Some(es) = c.find(key) {
                    for e in es.iter() {
                        seen = true;
                        let d = e.deps();
                        if !valid_option_accesses(&opts, d) {
                            opt_bad = true;
                        } else if !d.ext_gens().iter().all(|g| {
                            crate::env::environment::env_ext_get_gen_at(&env, g.fst()) == *g.snd()
                        }) {
                            ext_bad = true;
                        } else {
                            log_bad = true;
                        }
                    }
                }
            }
        }
        match (seen, ext_bad, log_bad, opt_bad) {
            (false, ..) => "absent",
            (true, true, _, _) => "ext_gen",
            (true, false, true, _) => "decl_log",
            _ => "options",
        }
    }

    /// `RecordedDeps.mergeInto child parent`.
    pub fn merge_into(child: &RecordedDeps, parent: RecordedDeps) -> RecordedDeps {
        // The new options: those the parent's base and the child's agree on, not recorded yet.
        let new: Vec<_> = child
            .options()
            .iter()
            .filter(|n| same_option(parent.base(), child.base(), n))
            .cloned()
            .collect();
        parent
            .update_options(|mut options| {
                for n in new {
                    if !options.iter().any(|x| *x == n) {
                        options = options.push(n);
                    }
                }
                options
            })
            .update_ext_gens(|mut ext_gens| {
                for d in child.ext_gens().iter() {
                    if !ext_gens.iter().any(|x| x.fst() == d.fst()) {
                        ext_gens = ext_gens.push(d.clone());
                    }
                }
                ext_gens
            })
    }

    pub(crate) type Cache = lean_types::lean::data::persistent_hash_map::PersistentHashMap<
        SynthInstanceCacheKey,
        List<SynthInstanceCacheEntry>,
    >;

    /// `SynthInstanceCache.insertEntry c key entry`: `entry` first, then the entries of `key` that
    /// recorded other option lookups or answers.
    pub(crate) fn insert_entry(
        c: Cache,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) -> Cache {
        c.alter(key, |entries| {
            let mut kept = vec![entry.clone()];
            if let Some(es) = entries {
                for e in es.iter() {
                    if !same_names(e.deps().options(), entry.deps().options())
                        || !same_options(e.deps().base(), entry.deps().base())
                    {
                        kept.push(e.clone());
                    }
                }
            }
            Some(List::from_vec(kept))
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

    /// `insertCacheEntry key entry persist`: into the transient tier, and the persistent one when
    /// `persist`.
    pub fn insert_cache_entry(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
        persist: bool,
    ) -> MetaResult<()> {
        if persist {
            insert_persistent(m, key.clone(), entry.clone());
        }
        insert_transient(m, key, entry);
        Ok(())
    }

    /// `modifyThe Core.State fun s => { s with env := s.env.setSynthCache (…insertEntry …) }`.
    fn insert_persistent(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) {
        m.inner_mut().state().update(|s| {
            let env = s.env().clone();
            let c = crate::meta::cache_keys::exports::environment_synth_cache(&env);
            let env = crate::meta::cache_keys::exports::environment_set_synth_cache(
                env,
                insert_entry(c, key, entry),
            );
            s.with_env(env)
        });
    }

    /// `modifyCache fun c => { c with synthInstance := c.synthInstance.insertEntry key entry }`.
    fn insert_transient(
        m: &mut MetaM<'_>,
        key: SynthInstanceCacheKey,
        entry: SynthInstanceCacheEntry,
    ) {
        crate::meta::imports::modify_meta_cache_field(
            m,
            crate::meta::imports::CACHE_SYNTH_INSTANCE,
            |c| insert_entry(c, key, entry),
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
        let find = |c: &Cache| -> Option<SynthInstanceCacheEntry> {
            c.find(&key)?
                .iter()
                .find(|e| valid_option_accesses(&opts, e.deps()) && valid_env_deps(&env, e.deps()))
                .cloned()
        };
        let transient = m.with_state(|s| s.cache().synth_instance().clone());
        // spec 027 FR12: what the transient tier holds for `key` decides the path (the persistent
        // one is the environment's, which a replay memo's entry is keyed by).
        let (entry, persistent) = if let Some(e) = find(&transient) {
            (e, false)
        } else if let Some(e) = find(&crate::meta::cache_keys::exports::environment_synth_cache(
            &env,
        )) {
            (e, true)
        } else {
            return Ok(lean_types::Option::none());
        };
        let tgen = lean::environment_tracked_gen(&env);
        let pos = env.decl_change_log().size().clone();
        let entry = if *entry.deps().base_tracked_gen() != tgen
            || *entry.deps().base_change_log_pos() != pos
        {
            let deps = entry
                .deps()
                .clone()
                .with_base_tracked_gen(tgen)
                .with_base_change_log_pos(pos);
            let entry = entry.with_deps(deps);
            if persistent {
                insert_persistent(m, key.clone(), entry.clone());
            } else {
                insert_transient(m, key.clone(), entry.clone());
            }
            entry
        } else {
            entry
        };
        Ok(lean_types::Option::some(entry))
    }

    /// `findCachedResult? key` outside Meta's monad: the entry for `key` whose recorded
    /// dependencies hold in `env` and `opts`, from `transient` or else from `env`'s persistent tier
    /// (not re-stamped, which only spares later lookups the checks).
    pub(crate) fn find_entry(
        transient: &Cache,
        env: &Environment,
        opts: &Options,
        key: &SynthInstanceCacheKey,
    ) -> Option<SynthInstanceCacheEntry> {
        let find = |c: &Cache| -> Option<SynthInstanceCacheEntry> {
            c.find(key)?
                .iter()
                .find(|e| valid_option_accesses(opts, e.deps()) && valid_env_deps(env, e.deps()))
                .cloned()
        };
        find(transient).or_else(|| {
            find(&crate::meta::cache_keys::exports::environment_synth_cache(
                env,
            ))
        })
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
    struct NormState {
        fvar_set: lean_types::lean::data::persistent_hash_set::PersistentHashSet<FVarId>,
        idx2fvar: Vec<Expr>,
        types: Vec<Expr>,
        bail: bool,
        stuck_type: Option<Expr>,
        decls: Vec<LocalDecl>,
        /// spec 023 FR84: the metavariables of the current depth as `mkTableKey` names them, in
        /// the free variables' types too (`None`: a type with a metavariable bails, as Lean's
        /// `SynthNorm` does).
        lvl: Option<MVarNorm>,
    }

    /// spec 023 FR84: a query's metavariables of the current depth as `mkTableKey` names them,
    /// numbered in order of appearance across the terms it normalizes: universe ones as `_tc.<i>`
    /// parameters, expression ones as `_tc.<i>` free variables (holes).
    struct MVarNorm {
        mctx: MetavarContext,
        lmap: HashMap<LevelMVarId, Level>,
        emap: HashMap<MVarId, Expr>,
        next_idx: usize,
    }

    impl MVarNorm {
        fn new(mctx: MetavarContext) -> Self {
            MVarNorm {
                mctx,
                lmap: HashMap::new(),
                emap: HashMap::new(),
                next_idx: 0,
            }
        }

        /// `e` with its metavariables of the current depth as parameters and holes; one of an
        /// outer depth stays.
        fn norm(&mut self, e: &Expr) -> Expr {
            let mut k = super::TableKey {
                next_idx: self.next_idx,
                visits: 0,
                lmap: std::mem::take(&mut self.lmap),
                emap: std::mem::take(&mut self.emap),
                mctx: &self.mctx,
            };
            let r = k.norm_expr(e);
            self.next_idx = k.next_idx;
            self.lmap = k.lmap;
            self.emap = k.emap;
            r
        }

        /// The parameters' names and the universe metavariables they stand for, by number.
        fn params(&self) -> (Vec<Name>, Vec<Level>) {
            (0..self.next_idx)
                .filter_map(|i| {
                    let p = Level::param(super::tc_name(i));
                    let (id, _) = self.lmap.iter().find(|(_, q)| **q == p)?;
                    Some((super::tc_name(i), Level::mvar(id.clone())))
                })
                .unzip()
        }

        /// The holes and the expression metavariables they stand for, by number.
        fn holes(&self) -> Vec<(Expr, MVarId)> {
            (0..self.next_idx)
                .filter_map(|i| {
                    let h = Expr::fvar(FVarId::mk(super::tc_name(i)));
                    let (id, _) = self.emap.iter().find(|(_, x)| **x == h)?;
                    Some((h, id.clone()))
                })
                .collect()
        }
    }

    /// spec 023 FR84: what a query keyed without its metavariables ([`normalize_mvars_q`]) needs
    /// to read an answer back and to key one: the parameters' names and the universe
    /// metavariables they stand for, the holes and the expression metavariables, and the closure's
    /// variables with each hole as its metavariable.
    pub struct MVarKey {
        names: Vec<Name>,
        lmvars: Vec<Level>,
        holes: Vec<(Expr, MVarId)>,
        subst: LArray<Expr>,
    }

    impl MVarKey {
        /// A kept answer, its closure's variables, parameters and holes as the query's.
        pub fn read(&self, e: &Expr) -> Expr {
            let e = lean::expr_instantiate_rev(e, &self.subst);
            if self.names.is_empty() {
                return e;
            }
            lean::expr_instantiate_level_params(
                &e,
                &List::from_vec(self.names.clone()),
                &List::from_vec(self.lmvars.clone()),
            )
        }

        /// An answer with the query's metavariables as the key's parameters and holes, if it
        /// holds no other metavariable (`mctx`: the context after the search) and no binder
        /// (`Lam`/`ForallE`/`LetE`: `SynthInstanceCacheKey` compares keys with `Expr.eqv`, which
        /// ignores binder names, so persisting a binder-bearing FR84 answer across declarations
        /// would leak the earlier declaration's binder name or `_hygCtx` hash where Lean searches
        /// fresh).
        pub fn key(&self, mctx: MetavarContext, value: &Expr) -> Option<Expr> {
            let mut n = MVarNorm::new(mctx);
            for (name, u) in self.names.iter().zip(&self.lmvars) {
                if let LevelView::Mvar { a0 } = u.view() {
                    n.lmap.insert(a0.clone(), Level::param(name.clone()));
                }
            }
            for (h, id) in &self.holes {
                n.emap.insert(id.clone(), h.clone());
            }
            n.next_idx = self.names.len() + self.holes.len();
            let start = n.next_idx;
            let r = n.norm(value);
            (!r.has_mvar() && n.next_idx == start && !expr_has_binder(&r)).then_some(r)
        }
    }

    /// Whether `root` contains any `Lam`, `ForallE`, or `LetE` binder (whose name `Expr.eqv`
    /// ignores in `SynthInstanceCacheKey` lookups).
    fn expr_has_binder(root: &Expr) -> bool {
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            match e.view() {
                ExprView::Lam { .. } | ExprView::ForallE { .. } | ExprView::LetE { .. } => {
                    return true;
                }
                ExprView::App { r#fn, arg } => {
                    stack.push(r#fn);
                    stack.push(arg);
                }
                ExprView::Mdata { expr, .. } | ExprView::Proj { r#struct: expr, .. } => {
                    stack.push(expr);
                }
                _ => {}
            }
        }
        false
    }

    /// spec 023 FR84: the local instances' closure as [`normalize_mvars_q`] last normalized it
    /// on the thread (the declarations it read, its variables and types, and the universe
    /// metavariables it named), which holds while the instances, those declarations and the
    /// metavariables' being unassigned do: a command's queries share their local instances, whose
    /// closure each normalization walked again (as `getClosure?` keeps Lean's in the context).
    struct ClosureMemo {
        local_insts: LArray<LocalInstance>,
        decls: Vec<LocalDecl>,
        fvar_set: lean_types::lean::data::persistent_hash_set::PersistentHashSet<FVarId>,
        idx2fvar: Vec<Expr>,
        types: Vec<Expr>,
        lmap: HashMap<LevelMVarId, Level>,
        next_idx: usize,
    }

    use slean_base::session_cache::Fresh as _;
    slean_base::session_cache! {
        static CLOSURE_MEMO: std::cell::RefCell<Option<ClosureMemo>> =
            const { std::cell::RefCell::new(None) };
    }

    fn closure_memo_get(
        m: &MetaM<'_>,
        mctx: &MetavarContext,
        local_insts: &LArray<LocalInstance>,
    ) -> Option<NormState> {
        let lctx = m.lctx().clone();
        CLOSURE_MEMO.with_fresh(|c| {
            let c = c.borrow();
            let x = c.as_ref()?;
            let same_decl =
                |d: &LocalDecl| match crate::meta::meta_basic::lctx_find(&lctx, d.fvar_id()) {
                    Some(d2) => {
                        d2.type_() == d.type_()
                            && decl_value(d2).is_some() == decl_value(d).is_some()
                    }
                    None => false,
                };
            let holds = x.local_insts.len() == local_insts.len()
                && x.local_insts
                    .iter()
                    .zip(local_insts.iter())
                    .all(|(a, b)| a == b)
                && x.decls.iter().all(same_decl)
                && x.lmap
                    .keys()
                    .all(|id| mctx.l_assignment().find(id).is_none());
            holds.then(|| NormState {
                fvar_set: x.fvar_set.clone(),
                idx2fvar: x.idx2fvar.clone(),
                types: x.types.clone(),
                decls: x.decls.clone(),
                lvl: Some(MVarNorm {
                    mctx: mctx.clone(),
                    lmap: x.lmap.clone(),
                    emap: HashMap::new(),
                    next_idx: x.next_idx,
                }),
                ..Default::default()
            })
        })
    }

    fn closure_memo_set(local_insts: &LArray<LocalInstance>, st: &NormState) {
        let Some(n) = &st.lvl else {
            return;
        };
        CLOSURE_MEMO.with_fresh(|c| {
            *c.borrow_mut() = Some(ClosureMemo {
                local_insts: local_insts.clone(),
                decls: st.decls.clone(),
                fvar_set: st.fvar_set.clone(),
                idx2fvar: st.idx2fvar.clone(),
                types: st.types.clone(),
                lmap: n.lmap.clone(),
                next_idx: n.next_idx,
            })
        });
    }

    impl Default for NormState {
        fn default() -> Self {
            NormState {
                fvar_set: PersistentHashSetExt::empty(),
                idx2fvar: Vec::new(),
                types: Vec::new(),
                bail: false,
                stuck_type: None,
                decls: Vec::new(),
                lvl: None,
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
            crate::lean_globals::lean::util::collect_f_vars::DEFAULT
                .get()
                .clone(),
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
            st.decls.push(decl.clone());
            if decl_value(&decl).is_some() {
                st.bail = true;
                return Ok(());
            }
            let mut ty = decl.type_().clone();
            if ty.has_mvar() {
                ty = m.instantiate_mvars(ty);
                if let Some(l) = st.lvl.as_mut().filter(|_| !ty.has_expr_mvar()) {
                    ty = l.norm(&ty);
                }
                if ty.has_mvar() {
                    st.bail = true;
                    st.stuck_type = Some(ty);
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

    /// `getClosure? localInsts`: the normalized closure of the local instances, memoized in the
    /// metavariable context.
    fn get_closure_q(
        m: &mut MetaM<'_>,
        local_insts: &LArray<LocalInstance>,
    ) -> MetaResult<Option<SynthNormClosure>> {
        let memo = crate::meta::cache_keys::exports::metavar_context_synth_norm_memo_q(&m.mctx());
        if let Some(memo) = memo.get() {
            let lctx = m.lctx().clone();
            let same_decl =
                |d: &LocalDecl| match crate::meta::meta_basic::lctx_find(&lctx, d.fvar_id()) {
                    Some(d2) => {
                        d2.type_() == d.type_()
                            && decl_value(d2).is_some() == decl_value(d).is_some()
                    }
                    None => false,
                };
            if memo.local_insts().len() == local_insts.len()
                && memo
                    .local_insts()
                    .iter()
                    .zip(local_insts.iter())
                    .all(|(a, b)| a == b)
                && memo.decls().iter().all(same_decl)
            {
                match memo.stuck_type_q().get() {
                    None => return Ok(memo.closure_q().get().cloned()),
                    Some(t) => {
                        if m.instantiate_mvars(t.clone()).has_mvar() {
                            return Ok(None);
                        }
                    }
                }
            }
        }
        let mut st = NormState::default();
        for li in local_insts.iter() {
            add_fvars(m, &mut st, li.fvar())?;
        }
        let closure = if st.bail {
            None
        } else {
            Some(SynthNormClosure::mk(
                st.fvar_set.clone(),
                LArray::from_vec(st.idx2fvar.clone()),
                LArray::from_vec(st.types.clone()),
            ))
        };
        let memo = SynthNormClosureMemo::mk(
            local_insts.clone(),
            LArray::from_vec(st.decls),
            lean_types::Option::from_option(closure.clone()),
            lean_types::Option::from_option(st.stuck_type),
        );
        m.modify_mctx(|mctx| {
            crate::meta::cache_keys::exports::metavar_context_set_synth_norm_memo(mctx, memo)
        });
        Ok(closure)
    }

    /// `SynthNorm.normalizeContext? cacheKeyType localInsts`: the free-variable-normalized cache
    /// context of a `.noMVars` query, if it can be soundly normalized.
    pub fn normalize_context_q(
        m: &mut MetaM<'_>,
        cache_key_type: Expr,
        local_insts: LArray<LocalInstance>,
    ) -> MetaResult<lean_types::Option<SynthNormContext>> {
        let Some(closure) = get_closure_q(m, &local_insts)? else {
            return Ok(lean_types::Option::none());
        };
        let mut st = NormState {
            fvar_set: closure.fvar_set().clone(),
            idx2fvar: closure.idx2fvar().iter().cloned().collect(),
            types: closure.types().iter().cloned().collect(),
            ..Default::default()
        };
        add_fvars(m, &mut st, &cache_key_type)?;
        if st.bail || st.idx2fvar.is_empty() {
            return Ok(lean_types::Option::none());
        }
        let idx2fvar = LArray::from_vec(st.idx2fvar);
        let canon: Vec<LocalInstance> = local_insts
            .iter()
            .map(|li| {
                li.clone()
                    .with_fvar(slean_leanobj::abstract_::abstract_(li.fvar(), &idx2fvar))
            })
            .collect();
        Ok(lean_types::Option::some(SynthNormContext::mk(
            slean_leanobj::abstract_::abstract_(&cache_key_type, &idx2fvar),
            LArray::from_vec(canon),
            LArray::from_vec(st.types),
            idx2fvar,
        )))
    }

    /// spec 023 FR84: the normalized context of a query whose metavariables are all of the
    /// current depth (`Module.{?u, ?v} R M` while a declaration's header, `R : Type ?u`, is
    /// elaborated; `AddCommMonoid (Shrink α ?h)`): its type with them as `mkTableKey` names them
    /// (universe ones `_tc.<i>` parameters, in the free variables' types too, expression ones
    /// `_tc.<i>` holes), each hole then a variable of the closure typed as its metavariable, and
    /// the whole normalized as a query without metavariables is (`normalizeContext?`). Its answer,
    /// kept under that key, outlives the command as a query without metavariables' does, where Lean
    /// keeps it in the command's transient tier only and searches again in every declaration. The
    /// search cannot assign them (they are outside its depth), so a query the same up to them gets
    /// the same answer, the metavariables it holds its own.
    pub fn normalize_mvars_q(
        m: &mut MetaM<'_>,
        cache_key_type: &Expr,
        local_insts: &LArray<LocalInstance>,
    ) -> MetaResult<Option<(SynthNormContext, MVarKey)>> {
        if !cache_key_type.has_mvar() {
            return Ok(None);
        }
        let mctx = m.mctx();
        let mut st = match closure_memo_get(m, &mctx, local_insts) {
            Some(st) => st,
            None => {
                let mut st = NormState {
                    lvl: Some(MVarNorm::new(mctx.clone())),
                    ..Default::default()
                };
                for li in local_insts.iter() {
                    add_fvars(m, &mut st, li.fvar())?;
                }
                if st.bail {
                    return Ok(None);
                }
                closure_memo_set(local_insts, &st);
                st
            }
        };
        let Some(n) = st.lvl.as_mut() else {
            return Ok(None);
        };
        let k = n.norm(cache_key_type);
        if k.has_mvar() {
            return Ok(None);
        }
        // Each hole a variable of the closure, after the variables its type mentions.
        let holes = n.holes();
        for (h, id) in &holes {
            let decl = lean::metavar_context_get_decl(&mctx, id.clone());
            let ty = m.instantiate_mvars(decl.r#type().clone());
            if ty.has_expr_mvar() {
                return Ok(None);
            }
            let Some(n) = st.lvl.as_mut() else {
                return Ok(None);
            };
            let ty = n.norm(&ty);
            if ty.has_mvar() {
                return Ok(None);
            }
            add_fvars(m, &mut st, &ty)?;
            if st.bail {
                return Ok(None);
            }
            let abstracted =
                slean_leanobj::abstract_::abstract_(&ty, &LArray::from_vec(st.idx2fvar.clone()));
            let ExprView::Fvar { fvar_id } = h.view() else {
                return Ok(None);
            };
            st.fvar_set = std::mem::replace(&mut st.fvar_set, PersistentHashSetExt::empty())
                .insert(fvar_id.clone());
            // A hole's type is marked: a key with a hole is never a key with a local of its type
            // (`Decidable ?p` stuck where `Decidable a` finds an instance).
            st.types.push(Expr::app(
                Expr::r#const(N_SLEAN_HOLE.get().clone(), List::from_vec(Vec::new())),
                abstracted,
            ));
            st.idx2fvar.push(h.clone());
        }
        add_fvars(m, &mut st, &k)?;
        let Some(n) = st.lvl.as_ref().filter(|_| !st.bail) else {
            return Ok(None);
        };
        // A hole numbered after the closure took its holes has no variable of its own.
        if n.holes().len() != holes.len() {
            return Ok(None);
        }
        let (names, lmvars) = n.params();
        let idx2fvar = LArray::from_vec(st.idx2fvar);
        let subst: Vec<Expr> = idx2fvar
            .iter()
            .map(|x| match holes.iter().find(|(h, _)| h == x) {
                Some((_, id)) => Expr::mvar(id.clone()),
                None => x.clone(),
            })
            .collect();
        let canon: Vec<LocalInstance> = local_insts
            .iter()
            .map(|li| {
                li.clone()
                    .with_fvar(slean_leanobj::abstract_::abstract_(li.fvar(), &idx2fvar))
            })
            .collect();
        Ok(Some((
            SynthNormContext::mk(
                slean_leanobj::abstract_::abstract_(&k, &idx2fvar),
                LArray::from_vec(canon),
                LArray::from_vec(st.types),
                idx2fvar,
            ),
            MVarKey {
                names,
                lmvars,
                holes,
                subst: LArray::from_vec(subst),
            },
        )))
    }

    /// spec 023 FR84: the value a query keyed without its metavariables keeps for a search that
    /// ended stuck (`isDefEqStuck`: it would assign one of them, outside its depth): the same query
    /// up to its metavariables ends stuck again (the search sees no more of them than the key
    /// holds), so a hit throws `isDefEqStuck` at once, where Lean searches again each time.
    pub fn stuck_value() -> AbstractMVarsResult {
        AbstractMVarsResult::mk(
            LArray::new(),
            LArray::new(),
            Expr::r#const(N_SLEAN_STUCK.get().clone(), List::from_vec(Vec::new())),
        )
    }

    /// Whether `r` is [`stuck_value`].
    pub fn is_stuck_value(r: &AbstractMVarsResult) -> bool {
        r.mvars().len() == 0
            && matches!(r.expr().view(), ExprView::Const { decl_name, .. } if decl_name == N_SLEAN_STUCK.get())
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

    /// `cacheResult cacheKey rawKey norm? log kind abstResult? result?`.
    #[allow(clippy::too_many_arguments)]
    #[allow(clippy::too_many_arguments)]
    pub fn cache_result(
        m: &mut MetaM<'_>,
        cache_key: SynthInstanceCacheKey,
        raw_key: SynthInstanceCacheKey,
        norm: &lean_types::Option<SynthNormContext>,
        mkey: Option<&dyn Fn(&Expr) -> Option<Expr>>,
        log: RecordedDeps,
        kind: u8,
        abst: &lean_types::Option<AbstractMVarsResult>,
        result: lean_types::Option<Expr>,
    ) -> MetaResult<()> {
        let value = cache_value_q(kind, abst, result);
        // The value under the normalized key: for a query keyed without its metavariables (spec
        // 023 FR84), with them as the key's parameters and holes (no entry if it holds another
        // metavariable or abstracts some), then abstracted over the closure's variables, the holes
        // among them.
        let nvalue = norm.get().and_then(|c| match value.get() {
            None => Some(lean_types::Option::none()),
            Some(r) => {
                let e = match mkey {
                    None => r.expr().clone(),
                    Some(f) => f(r.expr()).filter(|_| closed_abst(r))?,
                };
                let e = slean_leanobj::abstract_::abstract_(&e, c.idx2fvar());
                Some(lean_types::Option::some(r.clone().with_expr(e)))
            }
        });
        let entries = match nvalue {
            Some(nvalue) => {
                cache_entries_of(log, Some((raw_key, value)), Some((cache_key, nvalue)), kind)
            }
            // Without a normalized entry, the raw key's (the two keys are one without `norm`).
            None => cache_entries_of(log, Some((raw_key, value)), None, kind),
        };
        for (key, entry, persist) in entries {
            insert_cache_entry(m, key, entry, persist)?;
        }
        Ok(())
    }

    /// The entries `cacheResult` inserts from its parts: the raw key's entry (its key and
    /// `cacheValue?`), and, when the key is normalized, the normalized key's (its key and the value
    /// abstracted like it), each with whether it is persisted. A normalized query whose raw key
    /// names variables Meta never saw (the native engine's) has no raw entry.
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
        // Sorted names, and `base` restricted to them.
        let mut names: Vec<Name> = log.options().iter().cloned().collect();
        sort_quick_lt(&mut names);
        let mut base = crate::data::data::options::get_empty(Obj::boxed(0));
        for n in &names {
            if let Some(v) = crate::data::data::options::find_q(log.base(), n).get() {
                base = crate::data::data::options::insert(base, n.clone(), v.clone());
            }
        }
        let deps = log.with_options(LArray::from_vec(names)).with_base(base);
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

/// `panicCacheHitDiffers msg` (private, `@[noinline]`, SynthInstance.lean:1197): `panic! msg` in
/// `BaseIO`, Lean's panic message at the declaration and position the compiled code names.
fn panic_cache_hit_differs(msg: &str) {
    use lean_types::init::prelude::InhabitedApi as _;
    let text = format!(
        "PANIC at _private.Lean.Meta.SynthInstance.0.Lean.Meta.panicCacheHitDiffers Lean.Meta.SynthInstance:1198:9: {msg}"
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
