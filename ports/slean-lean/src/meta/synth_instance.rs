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
use crate::core::rt::trace::{
    default_trace_result, option_trace_result, with_trace_node, with_trace_node_prime,
};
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
    N_REDF = "redf";
    C_SYNTH = "Meta.synthInstance";
    C_INSTANCES = "Meta.synthInstance.instances";
    C_TRY_RESOLVE = "Meta.synthInstance.tryResolve";
    C_ANSWER = "Meta.synthInstance.answer";
    C_NEW_ANSWER = "Meta.synthInstance.newAnswer";
    C_UNUSED_ARGS = "Meta.synthInstance.unusedArgs";
    C_APPLY = "Meta.synthInstance.apply";
    C_RESUME = "Meta.synthInstance.resume";
    C_CACHE = "Meta.synthInstance.cache";
    C_SYNTH_PENDING = "Meta.synthPending";
    TYPECLASS = "typeclass";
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

// v4.37 rewrote type class resolution's cache (`SynthInstanceCache`, no synthNorm memo) and the
// ports of `synthInstanceCore?` and the engine below are held there (spec 036 FR2): on v4.37,
// [`synth_instance_core`] calls the compiled original and the engine is not compiled.

// ---------------------------------------------------------------------------------------------
// Tables.

/// `Instance`: a candidate and the order of its instance-implicit arguments.
#[derive(Clone)]
pub struct Instance {
    pub val: Expr,
    pub synth_order: LArray<Nat>,
}

struct GeneratorNode {
    mvar: Expr,
    key: Expr,
    mctx: MetavarContext,
    instances: Vec<Instance>,
    curr_instance_idx: usize,
    type_has_mvars: bool,
}

#[derive(Clone)]
struct ConsumerNode {
    mvar: Expr,
    key: Expr,
    mctx: MetavarContext,
    /// `subgoals : List Expr`, first first.
    subgoals: Vec<Expr>,
    size: usize,
}

#[derive(Clone)]
enum Waiter {
    ConsumerNode(ConsumerNode),
    Root,
}

#[derive(Clone)]
struct Answer {
    result: AbstractMVarsResult,
    result_type: Expr,
    size: usize,
}

impl Answer {
    fn num_mvars(&self) -> usize {
        self.result.mvars().len()
    }
}

#[derive(Clone)]
struct TableEntry {
    waiters: Vec<Waiter>,
    answers: Vec<Answer>,
}

// ---------------------------------------------------------------------------------------------
// `mkTableKey`: assignable metavariables become `_tc.<i>` free variables (and universe
// metavariables `_tc.<i>` parameters), numbered in order of appearance.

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

/// `mkTableKey e` (`e` has no assigned metavariables).
pub fn mk_table_key(m: &mut MetaM<'_>, e: &Expr) -> Expr {
    m.with_mctx_ref(|mctx| {
        let mut s = TableKey {
            next_idx: 0,
            visits: 0,
            lmap: HashMap::new(),
            emap: HashMap::new(),
            mctx,
        };
        let k = s.norm_expr(e);
        // spec 001 FR5: Lean's `normExpr` runs in `StateM`, a `(result, state)` pair per visit of
        // a node with metavariables, which this walk does not allocate.
        slean_leanobj::abi::add_heartbeats(s.visits as u64);
        k
    })
}

// ---------------------------------------------------------------------------------------------
// Instances and goals.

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
        let cls = C_INSTANCES.get();
        trace_m(m, cls, |_| {
            let vals: Vec<Expr> = out.iter().map(|i| i.val.clone()).collect();
            message::of_array_expr(&expr_array(&vals))
        })?;
        Ok(out)
    })
}

fn mk_fresh_expr_mvar(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
    lean::mk_fresh_expr_mvar(m, Some(ty), MetavarKind::Natural, Name::anonymous())
}

fn mk_forall_fvars(m: &mut MetaM<'_>, xs: &LArray<Expr>, e: Expr) -> MetaResult<Expr> {
    lean::mk_forall_fvars(m, xs, e, false, true, true, BinderInfo::Implicit)
}

fn mk_lambda_fvars(
    m: &mut MetaM<'_>,
    xs: &LArray<Expr>,
    e: Expr,
    eta_reduce: bool,
) -> MetaResult<Expr> {
    lean::mk_lambda_fvars(
        m,
        xs,
        e,
        false,
        true,
        eta_reduce,
        true,
        BinderInfo::Implicit,
    )
}

/// `mvarId.markInstanceTyped`.
fn mark_instance_typed(m: &mut MetaM<'_>, id: MVarId) -> MetaResult<()> {
    lean::mvar_id_mark_instance_typed(m, id)
}

/// `openAbstractMVarsResult a`: the value with the abstracted metavariables replaced by new ones.
fn open_abstract_mvars_result(m: &mut MetaM<'_>, a: &AbstractMVarsResult) -> MetaResult<Expr> {
    let r = lean::open_abstract_mvars_result(m, a.clone())?;
    Ok(r.snd().snd().clone())
}

fn mk_generator_node(
    m: &mut MetaM<'_>,
    key: Expr,
    mvar: Expr,
) -> MetaResult<Option<GeneratorNode>> {
    let mvar_type = m.infer_type(mvar.clone())?;
    let mvar_type = m.instantiate_mvars(mvar_type);
    let instances = get_instances(m, mvar_type.clone())?;
    if instances.is_empty() {
        return Ok(None);
    }
    let mctx = m.mctx();
    let n = instances.len();
    Ok(Some(GeneratorNode {
        mvar,
        key,
        mctx,
        instances,
        type_has_mvars: mvar_type.has_mvar(),
        curr_instance_idx: n,
    }))
}

/// `getSubgoals lctx localInsts xs inst`.
fn get_subgoals(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    local_insts: &LArray<LocalInstance>,
    xs: &LArray<Expr>,
    inst: &Instance,
) -> MetaResult<(Vec<Expr>, Expr, Expr)> {
    let mut inst_val = inst.val.clone();
    let mut inst_type = m.infer_type(inst_val.clone())?;
    let mut mvars: Vec<Expr> = Vec::new();
    let mut subst: LArray<Expr> = LArray::new();
    loop {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = inst_type.view()
        {
            let d = lean::expr_instantiate_rev(binder_type, &subst);
            let b = body.clone();
            let t = mk_forall_fvars(m, xs, d)?;
            let mvar = lean::mk_fresh_expr_mvar_at(
                m,
                lctx.clone(),
                local_insts.clone(),
                t,
                MetavarKind::Natural,
                Name::anonymous(),
                0,
            )?;
            subst = subst.push(lean::mk_app_n(mvar.clone(), xs));
            inst_val = Expr::app(inst_val, lean::mk_app_n(mvar.clone(), xs));
            inst_type = b;
            mvars.push(mvar);
        } else {
            inst_type = m.whnf(lean::expr_instantiate_rev(&inst_type, &subst))?;
            inst_val = lean::expr_instantiate_rev(&inst_val, &subst);
            subst = LArray::new();
            if !inst_type.is_forall() {
                break;
            }
        }
    }
    let inst_val = lean::expr_instantiate_rev(&inst_val, &subst);
    let inst_type_body = lean::expr_instantiate_rev(&inst_type, &subst);
    let subgoals = inst
        .synth_order
        .iter()
        .map(|i| mvars[i.to_small().expect("synthOrder index")].clone())
        .collect();
    Ok((subgoals, inst_val, inst_type_body))
}

/// `tryResolve mvar inst`: the metavariable context and the subgoals when `inst` applies.
fn try_resolve(
    m: &mut MetaM<'_>,
    mvar: &Expr,
    inst: &Instance,
) -> MetaResult<Option<(MetavarContext, Vec<Expr>)>> {
    if m.inner().is_diagnostics_enabled()
        && let Some(decl_name) = inst.val.get_app_fn().const_name()
    {
        lean::record_instance(m, decl_name.clone())?;
    }
    let mvar_type = m.infer_type(mvar.clone())?;
    let lctx = m.lctx().clone();
    let local_insts = m.local_instances().clone();
    m.forall_telescope_reducing(mvar_type, false, false, |m, xs, mvar_type_body| {
        let xs = expr_array(xs);
        let (subgoals, inst_val, inst_type_body) = get_subgoals(m, &lctx, &local_insts, &xs, inst)?;
        for g in &subgoals {
            mark_instance_typed(m, g.mvar_id().clone())?;
        }
        with_trace_node(
            m,
            C_TRY_RESOLVE.get(),
            option_trace_result,
            |m, _| {
                let mctx = m.mctx();
                m.with_mctx(mctx, |m| {
                    let a = m.instantiate_mvars(mvar_type_body.clone());
                    let b = m.instantiate_mvars(inst_type_body.clone());
                    Ok(m!(a, " ≟ ", b))
                })
            },
            |m| {
                if m.is_def_eq(mvar_type_body.clone(), inst_type_body.clone())? {
                    let inst_val = mk_lambda_fvars(m, &xs, inst_val.clone(), true)?;
                    if !m.instantiate_mvars(mvar_type_body.clone()).has_expr_mvar() {
                        assign(m, mvar.mvar_id().clone(), inst_val);
                    } else if !m.is_def_eq(mvar.clone(), inst_val)? {
                        return Ok(None);
                    }
                    return Ok(Some((m.mctx(), subgoals.clone())));
                }
                Ok(None)
            },
            true,
            "",
        )
    })
}

/// `hasUnusedArguments type`.
fn has_unused_arguments(e: &Expr) -> bool {
    match e.view() {
        ExprView::ForallE { body, .. } => {
            !lean::expr_has_loose_bvar(body, 0) || has_unused_arguments(body)
        }
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// The resolution loop.

struct Synth {
    max_result_size: usize,
    max_heartbeats: Nat,
    result: Option<AbstractMVarsResult>,
    generator_stack: Vec<GeneratorNode>,
    resume_stack: Vec<(ConsumerNode, Answer)>,
    table: HashMap<Expr, TableEntry>,
}

impl Synth {
    /// `SynthInstance.checkSystem`.
    fn check_system(&self, m: &mut MetaM<'_>) -> MetaResult<()> {
        let c = m.inner_mut();
        c.check_interrupted()?;
        let opt_name = lean::synth_instance_max_heartbeats_name();
        core_lean::core_check_max_heartbeats_core(c, "typeclass", &opt_name, &self.max_heartbeats)
    }

    /// `newSubgoal mctx key mvar waiter`.
    fn new_subgoal(
        &mut self,
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        key: Expr,
        mvar: Expr,
        waiter: Waiter,
    ) -> MetaResult<()> {
        m.with_mctx(mctx, |m| {
            with_trace_node_prime(
                m,
                C_SYNTH.get(),
                |m| match mk_generator_node(m, key.clone(), mvar.clone())? {
                    None => Ok(((), m!("no instances for ", key))),
                    Some(node) => {
                        let entry = TableEntry {
                            waiters: vec![waiter.clone()],
                            answers: Vec::new(),
                        };
                        self.generator_stack.push(node);
                        self.table.insert(key.clone(), entry);
                        Ok(((), m!("new goal ", key)))
                    }
                },
                true,
                "",
            )
        })
    }

    fn find_entry(&self, key: &Expr) -> Option<TableEntry> {
        self.table.get(key).cloned()
    }

    fn get_entry(&self, key: &Expr) -> TableEntry {
        match self.find_entry(key) {
            None => panic!("invalid key at synthInstance"),
            Some(e) => e,
        }
    }

    /// `mkTableKeyFor mctx mvar`.
    fn mk_table_key_for(
        &self,
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        mvar: &Expr,
    ) -> MetaResult<Expr> {
        m.with_mctx(mctx, |m| {
            let t = m.infer_type(mvar.clone())?;
            let t = m.instantiate_mvars(t);
            Ok(mk_table_key(m, &t))
        })
    }

    /// `tryAnswer mctx mvar answer`.
    fn try_answer(
        &self,
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        mvar: &Expr,
        answer: &Answer,
    ) -> MetaResult<Option<MetavarContext>> {
        m.with_mctx(mctx, |m| {
            let val = open_abstract_mvars_result(m, &answer.result)?;
            if m.is_def_eq(mvar.clone(), val)? {
                Ok(Some(m.mctx()))
            } else {
                Ok(None)
            }
        })
    }

    /// `wakeUp answer waiter`.
    fn wake_up(&mut self, m: &mut MetaM<'_>, answer: &Answer, waiter: &Waiter) -> MetaResult<()> {
        match waiter {
            Waiter::Root => {
                if answer.num_mvars() == 0 {
                    self.result = Some(answer.result.clone());
                } else {
                    let answer_expr = open_abstract_mvars_result(m, &answer.result)?;
                    trace_m(m, C_SYNTH.get(), |_| {
                        m!("skip answer containing metavariables ", answer_expr)
                    })?;
                }
            }
            Waiter::ConsumerNode(c) => self.resume_stack.push((c.clone(), answer.clone())),
        }
        Ok(())
    }

    /// `mkAnswer cNode`.
    fn mk_answer(&self, m: &mut MetaM<'_>, c: &ConsumerNode) -> MetaResult<Answer> {
        m.with_mctx(c.mctx.clone(), |m| {
            let val = m.instantiate_mvars(c.mvar.clone());
            trace_m(m, C_NEW_ANSWER.get(), |_| {
                m!("size: ", c.size, ", val: ", val)
            })?;
            let result = lean::abstract_mvars(m, val.clone(), true)?;
            let result_type = m.infer_type(result.expr().clone())?;
            Ok(Answer {
                result,
                result_type,
                size: c.size + 1,
            })
        })
    }

    /// `addAnswer cNode`.
    fn add_answer(&mut self, m: &mut MetaM<'_>, c: &ConsumerNode) -> MetaResult<()> {
        let max = self.max_result_size;
        m.with_mctx(c.mctx.clone(), |m| {
            if c.size >= max {
                if is_tracing_enabled_for(m.inner(), C_ANSWER.get()) {
                    let t = m.infer_type(c.mvar.clone())?;
                    let t = m.instantiate_mvars(t);
                    let cross = lean::cross_emoji();
                    let line = message::of_format(Format::line());
                    add_trace(
                        m,
                        C_ANSWER.get(),
                        m!(
                            cross.as_str().to_string(),
                            " ",
                            t,
                            line,
                            "(size: ",
                            c.size,
                            " ≥ ",
                            max,
                            ")"
                        ),
                    )?;
                }
                return Ok(());
            }
            with_trace_node(
                m,
                C_ANSWER.get(),
                default_trace_result,
                |m, _| {
                    let t = m.infer_type(c.mvar.clone())?;
                    Ok(m!(m.instantiate_mvars(t)))
                },
                |m| {
                    let answer = self.mk_answer(m, c)?;
                    let entry = self.get_entry(&c.key);
                    if entry
                        .answers
                        .iter()
                        .all(|old| old.result_type != answer.result_type)
                    {
                        let mut answers = entry.answers.clone();
                        answers.push(answer.clone());
                        self.table.insert(
                            c.key.clone(),
                            TableEntry {
                                waiters: entry.waiters.clone(),
                                answers,
                            },
                        );
                        for w in &entry.waiters {
                            self.wake_up(m, &answer, w)?;
                        }
                    }
                    Ok(())
                },
                true,
                "",
            )
        })
    }

    /// `removeUnusedArguments? mctx mvar`.
    fn remove_unused_arguments(
        &self,
        m: &mut MetaM<'_>,
        mctx: MetavarContext,
        mvar: &Expr,
    ) -> MetaResult<Option<(Expr, Expr)>> {
        m.with_mctx(mctx, |m| {
            let t = m.infer_type(mvar.clone())?;
            let mvar_type = m.instantiate_mvars(t);
            if !has_unused_arguments(&mvar_type) {
                return Ok(None);
            }
            m.forall_telescope(mvar_type.clone(), false, |m, xs, body| {
                // lean4#15639 (the same arguments, in the same order): the free variables of
                // `body` collected once, each shared subterm visited once, then each retained
                // binder's type added walking the binders backwards (a binder's type mentions
                // only earlier binders), instead of a `containsFVar` tree walk per binder and per
                // retained type, exponential on a type that is small as a DAG.
                let mut used = slean_leanobj::fx::FxHashSet::default();
                crate::meta::have_telescope::collect_fvars(&body, &mut used);
                let mut ys: Vec<Expr> = Vec::new();
                for x in xs.iter().rev() {
                    if used.contains(x.fvar_id()) {
                        ys.push(x.clone());
                        let xt = m.infer_type(x.clone())?;
                        crate::meta::have_telescope::collect_fvars(&xt, &mut used);
                    }
                }
                ys.reverse();
                let ys = expr_array(&ys);
                let mvar_type2 = mk_forall_fvars(m, &ys, body.clone())?;
                let xs_arr = expr_array(xs);
                m.with_local_decl(
                    N_REDF.get().clone(),
                    BinderInfo::Default,
                    mvar_type2.clone(),
                    |m, f| {
                        let inner =
                            mk_lambda_fvars(m, &xs_arr, lean::mk_app_n(f.clone(), &ys), true)?;
                        let transformer = mk_lambda_fvars(m, &expr_array(&[f]), inner, true)?;
                        trace_m(m, C_UNUSED_ARGS.get(), |_| {
                            m!(
                                mvar_type,
                                "\nhas unused arguments, reduced type",
                                indent_expr(&mvar_type2),
                                "\nTransformer",
                                indent_expr(&transformer)
                            )
                        })?;
                        Ok(Some((mvar_type2.clone(), transformer)))
                    },
                )
            })
        })
    }

    /// `consume cNode`.
    fn consume(&mut self, m: &mut MetaM<'_>, c: ConsumerNode) -> MetaResult<()> {
        let subgoals = m.with_mctx(c.mctx.clone(), |m| {
            c.subgoals
                .iter()
                .filter(|g| !is_assigned(m, g.mvar_id()))
                .cloned()
                .collect::<Vec<_>>()
        });
        let c = ConsumerNode { subgoals, ..c };
        let Some(mvar) = c.subgoals.first().cloned() else {
            return self.add_answer(m, &c);
        };
        let waiter = Waiter::ConsumerNode(c.clone());
        let key = self.mk_table_key_for(m, c.mctx.clone(), &mvar)?;
        match self.find_entry(&key) {
            None => match self.remove_unused_arguments(m, c.mctx.clone(), &mvar)? {
                None => self.new_subgoal(m, c.mctx.clone(), key, mvar, waiter),
                Some((mvar_type2, transformer)) => {
                    let key2 = m.with_mctx(c.mctx.clone(), |m| mk_table_key(m, &mvar_type2));
                    match self.find_entry(&key2) {
                        None => {
                            let (mctx2, mvar2) = m.with_mctx(c.mctx.clone(), |m| {
                                let mvar2 = mk_fresh_expr_mvar(m, mvar_type2.clone())?;
                                MetaResult::Ok((m.mctx(), mvar2))
                            })?;
                            let mut subgoals = vec![mvar2.clone()];
                            subgoals.extend(c.subgoals.iter().cloned());
                            let w = Waiter::ConsumerNode(ConsumerNode {
                                mctx: mctx2.clone(),
                                subgoals,
                                ..c.clone()
                            });
                            self.new_subgoal(m, mctx2, key2, mvar2, w)
                        }
                        Some(entry2) => {
                            let mut answers2 = Vec::new();
                            for a in &entry2.answers {
                                let a2 = m.with_mctx(c.mctx.clone(), |m| {
                                    let e = m.instantiate_mvars(a.result.expr().clone());
                                    let tr = lean::expr_beta_rev(
                                        transformer.clone(),
                                        &expr_array(&[e]),
                                        false,
                                        false,
                                    );
                                    let tr_type = m.infer_type(tr.clone())?;
                                    // `{ a with result.expr := tr, resultType := trType }`.
                                    MetaResult::Ok(Answer {
                                        result: a.result.clone().with_expr(tr),
                                        result_type: tr_type,
                                        size: a.size,
                                    })
                                })?;
                                answers2.push(a2);
                            }
                            for a in answers2 {
                                self.resume_stack.push((c.clone(), a));
                            }
                            let mut waiters = entry2.waiters.clone();
                            waiters.push(waiter);
                            self.table.insert(
                                key2,
                                TableEntry {
                                    waiters,
                                    answers: entry2.answers,
                                },
                            );
                            Ok(())
                        }
                    }
                }
            },
            Some(entry) => {
                for a in &entry.answers {
                    self.resume_stack.push((c.clone(), a.clone()));
                }
                let mut waiters = entry.waiters.clone();
                waiters.push(waiter);
                self.table.insert(
                    key,
                    TableEntry {
                        waiters,
                        answers: entry.answers,
                    },
                );
                Ok(())
            }
        }
    }

    /// `generate`: the next instance of the node on top of the generator stack.
    fn generate(&mut self, m: &mut MetaM<'_>) -> MetaResult<()> {
        let top = self.generator_stack.len() - 1;
        if self.generator_stack[top].curr_instance_idx == 0 {
            self.generator_stack.pop();
            return Ok(());
        }
        let g = &self.generator_stack[top];
        let key = g.key.clone();
        let idx = g.curr_instance_idx - 1;
        let inst = g.instances[idx].clone();
        let mctx = g.mctx.clone();
        let mvar = g.mvar.clone();
        let type_has_mvars = g.type_has_mvars;
        let (name, default) = lean::canon_instances_option();
        let canon = get_recorded_option_bool(m.inner_mut(), &name, default)?;
        if canon
            && !type_has_mvars
            && let Some(entry) = self.table.get(&key)
            && entry.answers.iter().any(|a| a.num_mvars() == 0)
        {
            self.generator_stack.pop();
            return Ok(());
        }
        m.with_mctx(mctx, |m| {
            with_trace_node(
                m,
                C_APPLY.get(),
                option_trace_result,
                |m, _| {
                    let t = m.infer_type(mvar.clone())?;
                    Ok(m!("apply ", inst.val, " to ", m.instantiate_mvars(t)))
                },
                |m| {
                    self.generator_stack[top].curr_instance_idx = idx;
                    if let Some((mctx, subgoals)) = try_resolve(m, &mvar, &inst)? {
                        self.consume(
                            m,
                            ConsumerNode {
                                key: key.clone(),
                                mvar: mvar.clone(),
                                subgoals,
                                mctx,
                                size: 0,
                            },
                        )?;
                        return Ok(Some(()));
                    }
                    Ok(None)
                },
                true,
                "",
            )
        })
        .map(drop)
    }

    /// `resume`: the answer on top of the resume stack solves its consumer's next subgoal.
    fn resume(&mut self, m: &mut MetaM<'_>) -> MetaResult<()> {
        let (c, answer) = self.resume_stack.pop().expect("resume stack");
        let Some(mvar) = c.subgoals.first().cloned() else {
            panic!("resume found no remaining subgoals");
        };
        let rest: Vec<Expr> = c.subgoals[1..].to_vec();
        let Some(mctx) = self.try_answer(m, c.mctx.clone(), &mvar, &answer)? else {
            return Ok(());
        };
        m.with_mctx(mctx.clone(), |m| {
            let goal = m.infer_type(c.mvar.clone())?;
            let subgoal = m.infer_type(mvar.clone())?;
            with_trace_node(
                m,
                C_RESUME.get(),
                default_trace_result,
                |m, _| {
                    m.with_mctx(c.mctx.clone(), |m| {
                        let a = m.instantiate_mvars(answer.result_type.clone());
                        let s = m.instantiate_mvars(subgoal.clone());
                        let g = m.instantiate_mvars(goal.clone());
                        Ok(m!("propagating ", a, " to subgoal ", s, " of ", g))
                    })
                },
                |m| {
                    trace_m(m, C_RESUME.get(), |_| m!("size: ", c.size + answer.size))?;
                    self.consume(
                        m,
                        ConsumerNode {
                            key: c.key.clone(),
                            mvar: c.mvar.clone(),
                            subgoals: rest.clone(),
                            mctx: mctx.clone(),
                            size: c.size + answer.size,
                        },
                    )
                },
                true,
                "",
            )
        })
    }

    /// `step`.
    fn step(&mut self, m: &mut MetaM<'_>) -> MetaResult<bool> {
        self.check_system(m)?;
        if !self.resume_stack.is_empty() {
            self.resume(m)?;
            Ok(true)
        } else if !self.generator_stack.is_empty() {
            self.generate(m)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// `synth`.
    fn synth(&mut self, m: &mut MetaM<'_>) -> MetaResult<Option<AbstractMVarsResult>> {
        loop {
            if !self.step(m)? {
                return Ok(None);
            }
            if let Some(r) = &self.result {
                return Ok(Some(r.clone()));
            }
        }
    }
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

/// `SynthInstance.main type maxResultSize`.
pub fn main(
    m: &mut MetaM<'_>,
    ty: Expr,
    max_result_size: usize,
) -> MetaResult<Option<AbstractMVarsResult>> {
    let hb = core_lean::get_num_heartbeats();
    let ctx = m.inner().ctx();
    let cold = crate::core::rt::core_m::copy_of(ctx.to_cold()).with_init_heartbeats(hb);
    let cctx = crate::core::rt::core_m::copy_of(&ctx).with_to_cold(cold);
    m.with_inner(
        |c| c.rebind(&cctx),
        |m| {
            let mvar = mk_fresh_expr_mvar(m, ty.clone())?;
            let key = mk_table_key(m, &ty);
            let mut s = Synth {
                max_result_size,
                max_heartbeats: get_max_heartbeats(m.options()),
                result: None,
                generator_stack: Vec::new(),
                resume_stack: Vec::new(),
                table: HashMap::new(),
            };
            try_catch_runtime(
                m,
                |m| {
                    let mctx = m.mctx();
                    s.new_subgoal(m, mctx, key, mvar, Waiter::Root)?;
                    s.synth(m)
                },
                |m, ex: Exception| {
                    if ex.is_runtime() {
                        let diag = lean::use_diagnostic_msg();
                        let exm = core_lean::exception_to_message_data(ex);
                        throw_error(
                            m,
                            m!("failed to synthesize", indent_expr(&ty), "\n", exm, diag),
                        )
                    } else {
                        Err(ex)
                    }
                },
            )
        },
    )
}

// ---------------------------------------------------------------------------------------------
// The entry points: `synthInstanceCore?` (preprocessing, the cache with its recorded
// dependencies, the search) and its wrappers. The cache helpers run Lean's compiled code.

/// `getRecordedOption opt` for a `Bool` option (`opt.name`, `opt.defValue`).
pub fn get_recorded_option_bool(c: &mut CoreM<'_>, name: &Name, default: bool) -> MetaResult<bool> {
    let raw = get_recorded_option_raw(c, name)?;
    Ok(match raw.get().map(|v| v.view()) {
        Some(DataValueView::OfBool { v }) => v,
        _ => default,
    })
}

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
                // Native type class resolution (spec 023 FR83): the native engine answers, Lean's
                // search only where it declines; with `SLEAN_DEBUG=synth-shadow`, Lean's search answers
                // and the native answer is compared with it.
                use crate::meta::whnf_shadow::synth_shadow::{
                    Native, Want, is_lean_stuck, native_main,
                };
                let before = m.mctx();
                let ngen = m.inner().with_state(|s| s.ngen().clone());
                if !crate::meta::whnf_shadow::synth_shadow::shadow_enabled() {
                    match native_main(
                        m,
                        &raw_key,
                        None,
                        &ty,
                        &t,
                        max_result_size,
                        before,
                        ngen,
                        Want::Promote,
                        0,
                    )? {
                        Some(Native::Answer(res)) => return Ok(res),
                        Some(Native::Stuck) => {
                            return crate::meta::basic_misc::throw_is_def_eq_stuck();
                        }
                        Some(Native::Stop(stop)) => return throw_synth_stop(m, &t, stop),
                        None => return main(m, t, max_result_size),
                    }
                }
                let pre = (
                    m.with_state(|s| s.cache().synth_instance().clone()),
                    m.env(),
                    crate::meta::whnf_shadow::meta_tiers::MetaTiers::of(m),
                );
                let t0 = std::time::Instant::now();
                let r = main(m, t.clone(), max_result_size);
                let obj_ns = t0.elapsed().as_nanos() as u64;
                let want = match &r {
                    Ok(res) => Some(Want::Answer(res)),
                    Err(e) if is_lean_stuck(e) => Some(Want::Stuck),
                    Err(_) => None,
                };
                if let Some(want) = want {
                    native_main(
                        m,
                        &raw_key,
                        Some(pre),
                        &ty,
                        &t,
                        max_result_size,
                        before,
                        ngen,
                        want,
                        obj_ns,
                    )?;
                }
                r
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
        trace_m(m, C_CACHE.get(), |_| m!("new: ", ty))?;
        let searched = run_search(m);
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
    #[lean_obj::lean_export("Lean.Meta.SynthInstance.getInstances", boxed)]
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

    #[lean_obj::lean_export("Lean.Meta.SynthInstance.getMaxHeartbeats", boxed)]
    pub fn get_max_heartbeats_ported(opts: &Options) -> Nat {
        super::get_max_heartbeats_ported(opts)
    }
    use super::*;
    use lean_types::lean::data::l_option::LOption as LeanLOption;

    fn max_size(o: lean_types::Option<Nat>) -> Option<usize> {
        o.get().map(|n| n.to_small().unwrap_or(usize::MAX))
    }

    /// `synthInstanceCore? type maxResultSize?`.
    #[lean_obj::lean_export("Lean.Meta.synthInstanceCore?", boxed)]
    pub fn synth_instance_core_q(
        m: &mut MetaM<'_>,
        ty: Expr,
        max_result_size: lean_types::Option<Nat>,
    ) -> MetaResult<lean_types::Option<Expr>> {
        synth_instance_core(m, ty, max_size(max_result_size)).map(lean_types::Option::from_option)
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

    /// `throwFailedToSynthesize type`.
    #[lean_obj::lean_export("Lean.Meta.throwFailedToSynthesize", boxed)]
    pub fn throw_failed_to_synthesize(m: &mut MetaM<'_>, ty: Expr) -> MetaResult<Expr> {
        super::throw_failed_to_synthesize(m, &ty)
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
        crate::meta::check::exports::check(m, result.clone(), TransparencyMode::All)?;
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

    /// `RecordedDeps.mergeInto child parent`.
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
        parent.with_options(options).with_ext_gens(ext_gens)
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
        crate::meta::whnf_memo::log_lookup(
            crate::meta::imports::CACHE_SYNTH_INSTANCE,
            key.as_obj(),
            transient.find(&key).map(|v| v.as_obj()),
        );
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
        /// holds no other metavariable (`mctx`: the context after the search).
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
            (!r.has_mvar() && n.next_idx == start).then_some(r)
        }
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

    thread_local! {
        static CLOSURE_MEMO: std::cell::RefCell<Option<ClosureMemo>> =
            const { std::cell::RefCell::new(None) };
    }

    fn closure_memo_get(
        m: &MetaM<'_>,
        mctx: &MetavarContext,
        local_insts: &LArray<LocalInstance>,
    ) -> Option<NormState> {
        let lctx = m.lctx().clone();
        CLOSURE_MEMO.with(|c| {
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
        CLOSURE_MEMO.with(|c| {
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
            st.types.push(abstracted);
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
