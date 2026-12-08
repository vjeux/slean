//! Port of Lean v4.36.0's `src/Lean/Meta/SynthInstance.lean` (Copyright Microsoft Corporation,
//! Apache 2.0): type class resolution by tabled resolution. The generator stack, the resume
//! stack and the table of goals are plain Rust (they never reach Lean code); the algorithm, its
//! order, its messages and its traces are Lean's.

use crate::basic::*;
use slean_core::core_m::{CoreOps, CoreResult};
use slean_core::exception::{Exception, ExceptionExt};
use slean_core::m;
use slean_core::message::{self, MessageData, indent_expr};
use slean_core::trace::{
    TraceM, add_trace, default_trace_result, get_nat, is_tracing_enabled_for, option_trace_result,
    with_trace_node, with_trace_node_prime,
};
use slean_core::views::nat_value;
use slean_core::views::*;
use slean_rt::lean::*;
use std::collections::HashMap;
use std::hash::{Hash, Hasher};

slean_leanobj::static_name!(N_TC = "_tc");
slean_leanobj::static_name!(N_REDF = "redf");
slean_leanobj::static_name!(C_SYNTH = "Meta.synthInstance");
slean_leanobj::static_name!(C_INSTANCES = "Meta.synthInstance.instances");
slean_leanobj::static_name!(C_TRY_RESOLVE = "Meta.synthInstance.tryResolve");
slean_leanobj::static_name!(C_ANSWER = "Meta.synthInstance.answer");
slean_leanobj::static_name!(C_NEW_ANSWER = "Meta.synthInstance.newAnswer");
slean_leanobj::static_name!(C_UNUSED_ARGS = "Meta.synthInstance.unusedArgs");
slean_leanobj::static_name!(C_APPLY = "Meta.synthInstance.apply");
slean_leanobj::static_name!(C_RESUME = "Meta.synthInstance.resume");

unsafe extern "C" {
    static l_Lean_Meta_synthInstance_maxHeartbeats: O;
    static l_Lean_Meta_backward_synthInstance_canonInstances: O;
    static l_Lean_useDiagnosticMsg: O;
    static l_Lean_crossEmoji: O;
    fn l_Lean_getRecordedOption___at___00Lean_Meta_SynthInstance_generate_spec__1(
        opt: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn l_Lean_MetavarContext_getLevelDepth(mctx: O, id: O) -> O;
    fn l_Lean_MetavarContext_getDecl(mctx: O, id: O) -> O;
    fn l_Lean_Name_num___override(p: O, i: O) -> O;
    fn l_Lean_mkLevelParam(n: O) -> O;
    fn l_Lean_Meta_getGlobalInstancesIndex(cctx: O, cst: O) -> O;
    fn l_Lean_Meta_getErasedInstances(cctx: O, cst: O) -> O;
    fn l_Lean_Meta_DiscrTree_getUnify___redArg(d: O, e: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Environment_contains(env: O, n: O, skip: u8) -> u8;
    fn l_Lean_Meta_mkFreshExprMVarAt(
        lctx: O,
        insts: O,
        ty: O,
        kind: u8,
        user_name: O,
        num_scope_args: O,
        ctx: O,
        st: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn l_Lean_Meta_mkFreshExprMVar(
        ty: O,
        kind: u8,
        user_name: O,
        ctx: O,
        st: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn l_Lean_Meta_mkForallFVars(
        xs: O,
        e: O,
        uo: u8,
        ulo: u8,
        gnl: u8,
        bi: u8,
        ctx: O,
        st: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn l_Lean_Meta_mkLambdaFVars(
        xs: O,
        e: O,
        uo: u8,
        ulo: u8,
        eta: u8,
        gnl: u8,
        bi: u8,
        ctx: O,
        st: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn lean_assign_mvar(mctx: O, id: O, val: O) -> O;
    fn l_Lean_mkAppN(f: O, args: O) -> O;
    fn lean_expr_instantiate_rev(e: O, subst: O) -> O;
    fn l_Lean_Expr_betaRev(f: O, rev: O, use_zeta: u8, preserve_mdata: u8) -> O;
    fn lean_expr_has_loose_bvar(e: O, i: O) -> u8;
    fn l_Lean_Expr_containsFVar(e: O, id: O) -> u8;
    fn l_Lean_Meta_abstractMVars(e: O, levels: u8, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_openAbstractMVarsResult(a: O, ctx: O, st: O, cctx: O, cst: O) -> O;
    fn l_Lean_Meta_recordInstance(n: O, ctx: O, st: O, cctx: O, cst: O) -> O;
}

fn sname(p: O) -> Name {
    unsafe {
        lean_inc(p);
        own(p)
    }
}

fn global<T: Handle>(p: O) -> T {
    unsafe {
        lean_inc(p);
        own(p)
    }
}

/// `opt.get opts` for a `Lean.Option Nat` global.
fn nat_option(opts: &Options, opt: O) -> usize {
    unsafe {
        let name = lean_ctor_get(opt, 0);
        let default = lean_ctor_get(opt, 1);
        get_nat(opts, name, lean_unbox(default))
    }
}

/// `SynthInstance.getMaxHeartbeats opts`.
pub fn get_max_heartbeats(opts: &Options) -> usize {
    nat_option(opts, unsafe { l_Lean_Meta_synthInstance_maxHeartbeats }) * 1000
}

/// `Name.mkNum `_tc i`.
fn tc_name(i: usize) -> Name {
    unsafe {
        own(l_Lean_Name_num___override(
            sname(N_TC.get()).into_raw(),
            nat(i).into_raw(),
        ))
    }
}

// ---------------------------------------------------------------------------------------------
// Tables.

/// `Instance`: a candidate and the order of its instance-implicit arguments.
#[derive(Clone)]
pub struct Instance {
    pub val: Expr,
    pub synth_order: Array<Nat>,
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

/// `AbstractMVarsResult`: `{ paramNames, mvars, expr }`.
#[derive(Clone)]
struct Answer {
    result: Obj,
    result_type: Expr,
    size: usize,
}

impl Answer {
    fn num_mvars(&self) -> usize {
        unsafe { lean_array_size(lean_ctor_get(self.result.as_raw(), 1)) }
    }
    fn expr(&self) -> Expr {
        unsafe { self.result.field::<Expr>(2) }.clone()
    }
}

#[derive(Clone)]
struct TableEntry {
    waiters: Vec<Waiter>,
    answers: Vec<Answer>,
}

/// An `Expr` key of `Std.HashMap Expr`: Lean's structural hash and equality.
struct Key(Expr);

impl Hash for Key {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(self.0.hash_());
    }
}
impl PartialEq for Key {
    fn eq(&self, o: &Key) -> bool {
        self.0.eqv(&o.0)
    }
}
impl Eq for Key {}

/// A `Name` (or `MVarId`, `LMVarId`) key: `Name.hash` and `Name.beq`.
struct NameKey(Obj);

impl Hash for NameKey {
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(unsafe { slean_leanobj::containers::name_hash(self.0.as_raw()) });
    }
}
impl PartialEq for NameKey {
    fn eq(&self, o: &NameKey) -> bool {
        unsafe { lean_name_eq(self.0.as_raw(), o.0.as_raw()) != 0 }
    }
}
impl Eq for NameKey {}

fn name_key(x: &impl Handle) -> NameKey {
    NameKey(cast(x))
}

// ---------------------------------------------------------------------------------------------
// `mkTableKey`: assignable metavariables become `_tc.<i>` free variables (and universe
// metavariables `_tc.<i>` parameters), numbered in order of appearance.

struct TableKey {
    next_idx: usize,
    lmap: HashMap<NameKey, Level>,
    emap: HashMap<NameKey, Expr>,
    mctx: MetavarContext,
}

impl TableKey {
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
                let depth: Nat = unsafe {
                    own(l_Lean_MetavarContext_getLevelDepth(
                        self.mctx.as_raw(),
                        a0.clone().into_raw(),
                    ))
                };
                if nat_value(&depth) != self.mctx.depth_() {
                    return u.clone();
                }
                if let Some(u2) = self.lmap.get(&name_key(a0)) {
                    return u2.clone();
                }
                let u2: Level =
                    unsafe { own(l_Lean_mkLevelParam(tc_name(self.next_idx).into_raw())) };
                self.next_idx += 1;
                self.lmap.insert(name_key(a0), u2.clone());
                u2
            }
            _ => u.clone(),
        }
    }

    fn is_assignable(&self, id: &MVarId) -> bool {
        let decl: Obj = unsafe {
            own(l_Lean_MetavarContext_getDecl(
                self.mctx.as_raw(),
                id.clone().into_raw(),
            ))
        };
        // `MetavarDecl.depth`.
        let decl: lean_abi::lean::metavar_context::MetavarDecl = unsafe { own(decl.into_raw()) };
        nat_value(decl.depth()) == self.mctx.depth_()
    }

    fn norm_expr(&mut self, e: &Expr) -> Expr {
        if !e.has_mvar() {
            return e.clone();
        }
        match e.view() {
            ExprView::Const { us, .. } => {
                let ls: Vec<Level> = us.iter().map(|u| self.norm_level(u)).collect();
                let mut l = List::nil();
                for u in ls.into_iter().rev() {
                    l = List::cons(u, l);
                }
                e.update_const(l)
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
                if let Some(e2) = self.emap.get(&name_key(mvar_id)) {
                    return e2.clone();
                }
                let e2 = Expr::fvar(cast(&tc_name(self.next_idx)));
                self.next_idx += 1;
                self.emap.insert(name_key(mvar_id), e2.clone());
                e2
            }
            _ => e.clone(),
        }
    }
}

/// `mkTableKey e` (`e` has no assigned metavariables).
pub fn mk_table_key(m: MetaM, e: &Expr) -> Expr {
    let mut s = TableKey {
        next_idx: 0,
        lmap: HashMap::new(),
        emap: HashMap::new(),
        mctx: m.mctx(),
    };
    let r = s.norm_expr(e);
    m.set_mctx(s.mctx);
    r
}

// ---------------------------------------------------------------------------------------------
// Instances and goals.

/// `getInstances type`: the global and local instances that may unify with `type`, in the
/// order they are tried last first.
pub fn get_instances(m: MetaM, ty: Expr) -> MetaResult<Vec<Instance>> {
    let local_instances = m.local_instances().clone();
    m.forall_telescope_reducing(ty, false, false, |m, _, ty| {
        let Some(class_name) = m.is_class(ty.clone())? else {
            return throw_error(m, m!("type class instance expected", indent_expr(&ty)));
        };
        let globals: Obj = m
            .core
            .run(|c, s| unsafe { l_Lean_Meta_getGlobalInstancesIndex(c, s) })?;
        let result: Array<Obj> = m.run_as(|c, s, cc, cs| unsafe {
            l_Lean_Meta_DiscrTree_getUnify___redArg(
                globals.into_raw(),
                ty.clone().into_raw(),
                c,
                s,
                cc,
                cs,
            )
        })?;
        let mut entries: Vec<Obj> = result.iter().cloned().collect();
        // `insertionSort fun e₁ e₂ => e₁.priority < e₂.priority`: stable.
        let priority = |e: &Obj| unsafe { e.field::<Nat>(2) }.clone();
        for i in 1..entries.len() {
            let mut j = i;
            while j > 0
                && unsafe {
                    lean_nat_lt(
                        priority(&entries[j]).as_raw(),
                        priority(&entries[j - 1]).as_raw(),
                    )
                }
            {
                entries.swap(j, j - 1);
                j -= 1;
            }
        }
        let erased: Obj = m
            .core
            .run(|c, s| unsafe { l_Lean_Meta_getErasedInstances(c, s) })?;
        let env = m.env();
        let exporting = unsafe { lean_ctor_get_uint8(env.as_raw(), 13 * 8) } != 0;
        let mut out = Vec::new();
        for e in &entries {
            let val: &Expr = unsafe { e.field(1) };
            let synth_order: Array<Nat> = unsafe { e.field::<Array<Nat>>(4) }.clone();
            match val.view() {
                ExprView::Const { decl_name, us } => {
                    if unsafe {
                        slean_leanobj::containers::phash_map::contains(
                            &slean_leanobj::containers::NAME,
                            erased.as_raw(),
                            decl_name.as_raw(),
                        )
                    } {
                        continue;
                    }
                    if exporting
                        && unsafe {
                            l_Lean_Environment_contains(
                                env.clone().into_raw(),
                                decl_name.clone().into_raw(),
                                1,
                            )
                        } == 0
                    {
                        continue;
                    }
                    let mut ls = Vec::new();
                    for _ in us.iter() {
                        ls.push(m.mk_fresh_level_mvar()?);
                    }
                    let mut l = List::nil();
                    for u in ls.into_iter().rev() {
                        l = List::cons(u, l);
                    }
                    out.push(Instance {
                        val: val.update_const(l),
                        synth_order,
                    });
                }
                _ => panic!("global instance is not a constant"),
            }
        }
        for linst in local_instances.iter() {
            if unsafe { lean_name_eq(linst.class_name().as_raw(), class_name.as_raw()) } != 0 {
                let fvar = linst.fvar().clone();
                let fvar_ty = m.infer_type(fvar.clone())?;
                let synth_order =
                    m.forall_telescope_reducing(fvar_ty, false, false, |m, xs, _| {
                        let mut order: Array<Nat> = Array::empty();
                        for (i, x) in xs.iter().enumerate() {
                            if m.get_fvar_local_decl(x)?.binder_info() == BinderInfo::InstImplicit {
                                order = order.push(nat(i));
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
        let cls = sname(C_INSTANCES.get());
        if is_tracing_enabled_for(m.core, &cls) {
            let vals: Vec<Expr> = out.iter().map(|i| i.val.clone()).collect();
            add_trace(m, &cls, message::of_array_expr(&expr_array(&vals)))?;
        }
        Ok(out)
    })
}

/// `throwError msg` in `MetaM`.
pub fn throw_error<T>(m: MetaM, msg: MessageData) -> MetaResult<T> {
    let r = m.core.ref_();
    let msg = m.add_message_context(msg)?;
    Err(Exception::error(r, msg))
}

fn mk_fresh_expr_mvar(m: MetaM, ty: Option<Expr>) -> MetaResult<Expr> {
    let ty = match ty {
        None => lean_abi::Option::none(),
        Some(t) => lean_abi::Option::some(t),
    };
    m.run_as(|c, s, cc, cs| unsafe {
        l_Lean_Meta_mkFreshExprMVar(ty.into_raw(), 0, lean_box(0), c, s, cc, cs)
    })
}

fn mk_forall_fvars(m: MetaM, xs: &Array<Expr>, e: Expr) -> MetaResult<Expr> {
    m.run_as(|c, s, cc, cs| unsafe {
        l_Lean_Meta_mkForallFVars(xs.as_raw(), e.into_raw(), 0, 1, 1, 1, c, s, cc, cs)
    })
}

fn mk_lambda_fvars(m: MetaM, xs: &Array<Expr>, e: Expr, eta_reduce: bool) -> MetaResult<Expr> {
    m.run_as(|c, s, cc, cs| unsafe {
        l_Lean_Meta_mkLambdaFVars(
            xs.as_raw(),
            e.into_raw(),
            0,
            1,
            eta_reduce as u8,
            1,
            1,
            c,
            s,
            cc,
            cs,
        )
    })
}

fn mk_app_n(f: Expr, args: &Array<Expr>) -> Expr {
    unsafe { own(l_Lean_mkAppN(f.into_raw(), args.as_raw())) }
}

fn instantiate_rev(e: &Expr, subst: &Array<Expr>) -> Expr {
    unsafe { own(lean_expr_instantiate_rev(e.as_raw(), subst.as_raw())) }
}

fn mvar_id(e: &Expr) -> MVarId {
    match e.view() {
        ExprView::Mvar { mvar_id } => mvar_id.clone(),
        _ => panic!("mvar expected"),
    }
}

fn fvar_id(e: &Expr) -> FVarId {
    match e.view() {
        ExprView::Fvar { fvar_id } => fvar_id.clone(),
        _ => panic!("fvar expected"),
    }
}

/// `mvarId.assign val`.
fn assign(m: MetaM, id: MVarId, val: Expr) {
    m.modify_mctx(|mctx| unsafe {
        own(lean_assign_mvar(
            mctx.into_raw(),
            id.into_raw(),
            val.into_raw(),
        ))
    });
}

unsafe extern "C" {
    fn l_Lean_instHashableMVarId_hash(id: O) -> u64;
}

unsafe fn mvar_id_hash(k: O) -> u64 {
    unsafe { l_Lean_instHashableMVarId_hash(k) }
}

unsafe fn mvar_id_eq(a: O, b: O) -> bool {
    unsafe { lean_name_eq(a, b) != 0 }
}

/// `MVarId` keys: the derived `Hashable MVarId` (`mixHash 0 name.hash`), not `Name.hash`.
const MVAR_ID: slean_leanobj::containers::KeyOps = slean_leanobj::containers::KeyOps {
    hash: mvar_id_hash,
    eq: mvar_id_eq,
};

/// `mvarId.isAssigned`.
fn is_assigned(m: MetaM, id: &MVarId) -> bool {
    let mctx = m.state().mctx().clone();
    unsafe {
        slean_leanobj::containers::phash_map::contains(
            &MVAR_ID,
            mctx.e_assignment().as_raw(),
            id.as_raw(),
        )
    }
}

static INSTANCE_TYPED_EMPTY: slean_leanobj::statics::ObjOnce =
    slean_leanobj::statics::ObjOnce::new();

/// `mvarId.markInstanceTyped`.
fn mark_instance_typed(m: MetaM, id: MVarId) {
    m.modify_mctx(|mctx| {
        let set = mctx.instance_typed_m_vars().clone();
        let mctx = mctx.with_instance_typed_m_vars(unsafe { own(lean_box(0)) });
        let set = unsafe {
            own(slean_leanobj::containers::phash_map::insert(
                &MVAR_ID,
                slean_leanobj::containers::phash_map::REUSE,
                &INSTANCE_TYPED_EMPTY,
                set.into_raw(),
                id.into_raw(),
                lean_box(0),
            ))
        };
        mctx.with_instance_typed_m_vars(set)
    });
}

/// `openAbstractMVarsResult a`: the value with the abstracted metavariables replaced by new ones.
fn open_abstract_mvars_result(m: MetaM, a: &Obj) -> MetaResult<Expr> {
    let r: Obj = m.run(|c, s, cc, cs| unsafe {
        l_Lean_Meta_openAbstractMVarsResult(a.clone().into_raw(), c, s, cc, cs)
    })?;
    // `(mvars, bis, e)`.
    let rest: &Obj = unsafe { r.field(1) };
    Ok(unsafe { rest.field::<Expr>(1) }.clone())
}

fn mk_generator_node(m: MetaM, key: Expr, mvar: Expr) -> MetaResult<Option<GeneratorNode>> {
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
    m: MetaM,
    lctx: &LocalContext,
    local_insts: &Array<LocalInstance>,
    xs: &Array<Expr>,
    inst: &Instance,
) -> MetaResult<(Vec<Expr>, Expr, Expr)> {
    let mut inst_val = inst.val.clone();
    let mut inst_type = m.infer_type(inst_val.clone())?;
    let mut mvars: Vec<Expr> = Vec::new();
    let mut subst: Array<Expr> = Array::empty();
    loop {
        if let ExprView::ForallE {
            binder_type, body, ..
        } = inst_type.view()
        {
            let d = instantiate_rev(binder_type, &subst);
            let b = body.clone();
            let t = mk_forall_fvars(m, xs, d)?;
            let mvar: Expr = m.run_as(|c, s, cc, cs| unsafe {
                l_Lean_Meta_mkFreshExprMVarAt(
                    lctx.clone().into_raw(),
                    local_insts.clone().into_raw(),
                    t.into_raw(),
                    0,
                    lean_box(0),
                    lean_box(0),
                    c,
                    s,
                    cc,
                    cs,
                )
            })?;
            subst = subst.push(mk_app_n(mvar.clone(), xs));
            inst_val = Expr::app(inst_val, mk_app_n(mvar.clone(), xs));
            inst_type = b;
            mvars.push(mvar);
        } else {
            inst_type = m.whnf(instantiate_rev(&inst_type, &subst))?;
            inst_val = instantiate_rev(&inst_val, &subst);
            subst = Array::empty();
            if !inst_type.is_forall() {
                break;
            }
        }
    }
    let inst_val = instantiate_rev(&inst_val, &subst);
    let inst_type_body = instantiate_rev(&inst_type, &subst);
    let subgoals = inst
        .synth_order
        .iter()
        .map(|i| mvars[nat_value(i)].clone())
        .collect();
    Ok((subgoals, inst_val, inst_type_body))
}

/// `tryResolve mvar inst`: the metavariable context and the subgoals when `inst` applies.
fn try_resolve(
    m: MetaM,
    mvar: &Expr,
    inst: &Instance,
) -> MetaResult<Option<(MetavarContext, Vec<Expr>)>> {
    if m.core.is_diagnostics_enabled()
        && let ExprView::Const { decl_name, .. } = inst.val.get_app_fn().view()
    {
        m.run(|c, s, cc, cs| unsafe {
            l_Lean_Meta_recordInstance(decl_name.clone().into_raw(), c, s, cc, cs)
        })?;
    }
    let mvar_type = m.infer_type(mvar.clone())?;
    let lctx = m.lctx().clone();
    let local_insts = m.local_instances().clone();
    m.forall_telescope_reducing(mvar_type, false, false, |m, xs, mvar_type_body| {
        let xs = expr_array(xs);
        let (subgoals, inst_val, inst_type_body) = get_subgoals(m, &lctx, &local_insts, &xs, inst)?;
        for g in &subgoals {
            mark_instance_typed(m, mvar_id(g));
        }
        let cls = sname(C_TRY_RESOLVE.get());
        with_trace_node(
            m,
            &cls,
            option_trace_result,
            |_| {
                let mctx = m.mctx();
                m.with_mctx(mctx, |m| {
                    let a = m.instantiate_mvars(mvar_type_body.clone());
                    let b = m.instantiate_mvars(inst_type_body.clone());
                    Ok(m!(a, " ≟ ", b))
                })
            },
            || {
                if m.is_def_eq(mvar_type_body.clone(), inst_type_body.clone())? {
                    let inst_val = mk_lambda_fvars(m, &xs, inst_val.clone(), true)?;
                    if !m.instantiate_mvars(mvar_type_body.clone()).has_expr_mvar() {
                        assign(m, mvar_id(mvar), inst_val);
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

// ---------------------------------------------------------------------------------------------
// The resolution loop.

struct Synth<'a> {
    m: MetaM<'a>,
    max_result_size: usize,
    max_heartbeats: Nat,
    result: Option<Obj>,
    generator_stack: Vec<GeneratorNode>,
    resume_stack: Vec<(ConsumerNode, Answer)>,
    table: HashMap<Key, TableEntry>,
}

impl Synth<'_> {
    /// `SynthInstance.checkSystem`.
    fn check_system(&self) -> MetaResult<()> {
        self.m.core.check_interrupted()?;
        let opt: Obj = global(unsafe { l_Lean_Meta_synthInstance_maxHeartbeats });
        let opt_name: Name = unsafe { opt.field::<Name>(0) }.clone();
        self.m
            .core
            .check_max_heartbeats_core("typeclass", &opt_name, &self.max_heartbeats)
    }

    /// `newSubgoal mctx key mvar waiter`.
    fn new_subgoal(
        &mut self,
        mctx: MetavarContext,
        key: Expr,
        mvar: Expr,
        waiter: Waiter,
    ) -> MetaResult<()> {
        let m = self.m;
        let cls = sname(C_SYNTH.get());
        m.with_mctx(mctx, |m| {
            with_trace_node_prime(
                m,
                &cls,
                || match mk_generator_node(m, key.clone(), mvar.clone())? {
                    None => Ok(((), m!("no instances for ", key))),
                    Some(node) => {
                        let entry = TableEntry {
                            waiters: vec![waiter.clone()],
                            answers: Vec::new(),
                        };
                        self.generator_stack.push(node);
                        self.table.insert(Key(key.clone()), entry);
                        Ok(((), m!("new goal ", key)))
                    }
                },
                true,
                "",
            )
        })
    }

    fn find_entry(&self, key: &Expr) -> Option<TableEntry> {
        self.table.get(&Key(key.clone())).cloned()
    }

    fn get_entry(&self, key: &Expr) -> TableEntry {
        match self.find_entry(key) {
            None => panic!("invalid key at synthInstance"),
            Some(e) => e,
        }
    }

    /// `mkTableKeyFor mctx mvar`.
    fn mk_table_key_for(&self, mctx: MetavarContext, mvar: &Expr) -> MetaResult<Expr> {
        self.m.with_mctx(mctx, |m| {
            let t = m.infer_type(mvar.clone())?;
            let t = m.instantiate_mvars(t);
            Ok(mk_table_key(m, &t))
        })
    }

    /// `tryAnswer mctx mvar answer`.
    fn try_answer(
        &self,
        mctx: MetavarContext,
        mvar: &Expr,
        answer: &Answer,
    ) -> MetaResult<Option<MetavarContext>> {
        self.m.with_mctx(mctx, |m| {
            let val = open_abstract_mvars_result(m, &answer.result)?;
            if m.is_def_eq(mvar.clone(), val)? {
                Ok(Some(m.mctx()))
            } else {
                Ok(None)
            }
        })
    }

    /// `wakeUp answer waiter`.
    fn wake_up(&mut self, answer: &Answer, waiter: &Waiter) -> MetaResult<()> {
        match waiter {
            Waiter::Root => {
                if answer.num_mvars() == 0 {
                    self.result = Some(answer.result.clone());
                } else {
                    let m = self.m;
                    let answer_expr = open_abstract_mvars_result(m, &answer.result)?;
                    let cls = sname(C_SYNTH.get());
                    if is_tracing_enabled_for(m.core, &cls) {
                        add_trace(
                            m,
                            &cls,
                            m!("skip answer containing metavariables ", answer_expr),
                        )?;
                    }
                }
            }
            Waiter::ConsumerNode(c) => self.resume_stack.push((c.clone(), answer.clone())),
        }
        Ok(())
    }

    /// `mkAnswer cNode`.
    fn mk_answer(&self, c: &ConsumerNode) -> MetaResult<Answer> {
        self.m.with_mctx(c.mctx.clone(), |m| {
            let val = m.instantiate_mvars(c.mvar.clone());
            let cls = sname(C_NEW_ANSWER.get());
            if is_tracing_enabled_for(m.core, &cls) {
                add_trace(m, &cls, m!("size: ", c.size, ", val: ", val))?;
            }
            let result: Obj = m.run(|ctx, s, cc, cs| unsafe {
                l_Lean_Meta_abstractMVars(val.clone().into_raw(), 1, ctx, s, cc, cs)
            })?;
            let result_type = m.infer_type(unsafe { result.field::<Expr>(2) }.clone())?;
            Ok(Answer {
                result,
                result_type,
                size: c.size + 1,
            })
        })
    }

    /// `addAnswer cNode`.
    fn add_answer(&mut self, c: &ConsumerNode) -> MetaResult<()> {
        let m = self.m;
        let max = self.max_result_size;
        m.with_mctx(c.mctx.clone(), |m| {
            if c.size >= max {
                let cls = sname(C_ANSWER.get());
                if is_tracing_enabled_for(m.core, &cls) {
                    let t = m.infer_type(c.mvar.clone())?;
                    let t = m.instantiate_mvars(t);
                    let cross: lean_abi::Str = global(unsafe { l_Lean_crossEmoji });
                    let line = MessageData::of_format_with_infos(unsafe {
                        own(format_with_infos_line().into_raw())
                    });
                    add_trace(
                        m,
                        &cls,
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
            let cls = sname(C_ANSWER.get());
            with_trace_node(
                m,
                &cls,
                default_trace_result,
                |_| {
                    let t = m.infer_type(c.mvar.clone())?;
                    Ok(m!(m.instantiate_mvars(t)))
                },
                || {
                    let answer = self.mk_answer(c)?;
                    let entry = self.get_entry(&c.key);
                    if entry
                        .answers
                        .iter()
                        .all(|old| !old.result_type.eqv(&answer.result_type))
                    {
                        let mut answers = entry.answers.clone();
                        answers.push(answer.clone());
                        self.table.insert(
                            Key(c.key.clone()),
                            TableEntry {
                                waiters: entry.waiters.clone(),
                                answers,
                            },
                        );
                        for w in &entry.waiters {
                            self.wake_up(&answer, w)?;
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
        mctx: MetavarContext,
        mvar: &Expr,
    ) -> MetaResult<Option<(Expr, Expr)>> {
        self.m.with_mctx(mctx, |m| {
            let t = m.infer_type(mvar.clone())?;
            let mvar_type = m.instantiate_mvars(t);
            if !has_unused_arguments(&mvar_type) {
                return Ok(None);
            }
            m.forall_telescope(mvar_type.clone(), false, |m, xs, body| {
                let mut ys: Vec<Expr> = Vec::new();
                for x in xs.iter().rev() {
                    let id = fvar_id(x);
                    if unsafe { l_Lean_Expr_containsFVar(body.as_raw(), id.as_raw()) } != 0 {
                        ys.insert(0, x.clone());
                    } else {
                        let mut any = false;
                        for y in &ys {
                            let yt = m.infer_type(y.clone())?;
                            if unsafe { l_Lean_Expr_containsFVar(yt.as_raw(), id.as_raw()) } != 0 {
                                any = true;
                                break;
                            }
                        }
                        if any {
                            ys.insert(0, x.clone());
                        }
                    }
                }
                let ys = expr_array(&ys);
                let mvar_type2 = mk_forall_fvars(m, &ys, body.clone())?;
                let xs_arr = expr_array(xs);
                m.with_local_decl(
                    sname(N_REDF.get()),
                    BinderInfo::Default,
                    mvar_type2.clone(),
                    |m, f| {
                        let inner = mk_lambda_fvars(m, &xs_arr, mk_app_n(f.clone(), &ys), true)?;
                        let transformer = mk_lambda_fvars(m, &expr_array(&[f]), inner, true)?;
                        let cls = sname(C_UNUSED_ARGS.get());
                        if is_tracing_enabled_for(m.core, &cls) {
                            add_trace(
                                m,
                                &cls,
                                m!(
                                    mvar_type,
                                    "\nhas unused arguments, reduced type",
                                    indent_expr(&mvar_type2),
                                    "\nTransformer",
                                    indent_expr(&transformer)
                                ),
                            )?;
                        }
                        Ok(Some((mvar_type2.clone(), transformer)))
                    },
                )
            })
        })
    }

    /// `consume cNode`.
    fn consume(&mut self, c: ConsumerNode) -> MetaResult<()> {
        let m = self.m;
        let subgoals = m.with_mctx(c.mctx.clone(), |m| {
            Ok(c.subgoals
                .iter()
                .filter(|g| !is_assigned(m, &mvar_id(g)))
                .cloned()
                .collect::<Vec<_>>())
        })?;
        let c = ConsumerNode { subgoals, ..c };
        let Some(mvar) = c.subgoals.first().cloned() else {
            return self.add_answer(&c);
        };
        let waiter = Waiter::ConsumerNode(c.clone());
        let key = self.mk_table_key_for(c.mctx.clone(), &mvar)?;
        match self.find_entry(&key) {
            None => match self.remove_unused_arguments(c.mctx.clone(), &mvar)? {
                None => self.new_subgoal(c.mctx.clone(), key, mvar, waiter),
                Some((mvar_type2, transformer)) => {
                    let key2 = m.with_mctx(c.mctx.clone(), |m| Ok(mk_table_key(m, &mvar_type2)))?;
                    match self.find_entry(&key2) {
                        None => {
                            let (mctx2, mvar2) = m.with_mctx(c.mctx.clone(), |m| {
                                let mvar2 = mk_fresh_expr_mvar(m, Some(mvar_type2.clone()))?;
                                Ok((m.mctx(), mvar2))
                            })?;
                            let mut subgoals = vec![mvar2.clone()];
                            subgoals.extend(c.subgoals.iter().cloned());
                            let w = Waiter::ConsumerNode(ConsumerNode {
                                mctx: mctx2.clone(),
                                subgoals,
                                ..c.clone()
                            });
                            self.new_subgoal(mctx2, key2, mvar2, w)
                        }
                        Some(entry2) => {
                            let mut answers2 = Vec::new();
                            for a in &entry2.answers {
                                let a2 = m.with_mctx(c.mctx.clone(), |m| {
                                    let e = m.instantiate_mvars(a.expr());
                                    let rev = expr_array(&[e]);
                                    let tr: Expr = unsafe {
                                        own(l_Lean_Expr_betaRev(
                                            transformer.clone().into_raw(),
                                            rev.as_raw(),
                                            0,
                                            0,
                                        ))
                                    };
                                    let tr_type = m.infer_type(tr.clone())?;
                                    // `{ a with result.expr := tr, resultType := trType }`.
                                    let r = &a.result;
                                    let result = Obj::ctor(
                                        0,
                                        [
                                            unsafe { r.field::<Obj>(0) }.clone(),
                                            unsafe { r.field::<Obj>(1) }.clone(),
                                            lean_abi::obj::into_obj(tr),
                                        ],
                                        0,
                                    );
                                    Ok(Answer {
                                        result,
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
                                Key(key2),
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
                    Key(key),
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
    fn generate(&mut self) -> MetaResult<()> {
        let m = self.m;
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
        let canon: Obj = m.core.run(|c, s| unsafe {
            l_Lean_getRecordedOption___at___00Lean_Meta_SynthInstance_generate_spec__1(
                l_Lean_Meta_backward_synthInstance_canonInstances,
                c,
                s,
            )
        })?;
        if canon.unbox() != 0
            && !type_has_mvars
            && let Some(entry) = self.table.get(&Key(key.clone()))
            && entry.answers.iter().any(|a| a.num_mvars() == 0)
        {
            self.generator_stack.pop();
            return Ok(());
        }
        let cls = sname(C_APPLY.get());
        m.with_mctx(mctx, |m| {
            with_trace_node(
                m,
                &cls,
                option_trace_result,
                |_| {
                    let t = m.infer_type(mvar.clone())?;
                    Ok(m!("apply ", inst.val, " to ", m.instantiate_mvars(t)))
                },
                || {
                    self.generator_stack[top].curr_instance_idx = idx;
                    if let Some((mctx, subgoals)) = try_resolve(m, &mvar, &inst)? {
                        self.consume(ConsumerNode {
                            key: key.clone(),
                            mvar: mvar.clone(),
                            subgoals,
                            mctx,
                            size: 0,
                        })?;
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
    fn resume(&mut self) -> MetaResult<()> {
        let m = self.m;
        let (c, answer) = self.resume_stack.pop().expect("resume stack");
        let Some(mvar) = c.subgoals.first().cloned() else {
            panic!("resume found no remaining subgoals");
        };
        let rest: Vec<Expr> = c.subgoals[1..].to_vec();
        let Some(mctx) = self.try_answer(c.mctx.clone(), &mvar, &answer)? else {
            return Ok(());
        };
        m.with_mctx(mctx.clone(), |m| {
            let goal = m.infer_type(c.mvar.clone())?;
            let subgoal = m.infer_type(mvar.clone())?;
            let cls = sname(C_RESUME.get());
            with_trace_node(
                m,
                &cls,
                default_trace_result,
                |_| {
                    m.with_mctx(c.mctx.clone(), |m| {
                        let a = m.instantiate_mvars(answer.result_type.clone());
                        let s = m.instantiate_mvars(subgoal.clone());
                        let g = m.instantiate_mvars(goal.clone());
                        Ok(m!("propagating ", a, " to subgoal ", s, " of ", g))
                    })
                },
                || {
                    if is_tracing_enabled_for(m.core, &cls) {
                        add_trace(m, &cls, m!("size: ", c.size + answer.size))?;
                    }
                    self.consume(ConsumerNode {
                        key: c.key.clone(),
                        mvar: c.mvar.clone(),
                        subgoals: rest.clone(),
                        mctx: mctx.clone(),
                        size: c.size + answer.size,
                    })
                },
                true,
                "",
            )
        })
    }

    /// `step`.
    fn step(&mut self) -> MetaResult<bool> {
        self.check_system()?;
        if !self.resume_stack.is_empty() {
            self.resume()?;
            Ok(true)
        } else if !self.generator_stack.is_empty() {
            self.generate()?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// `synth`.
    fn synth(&mut self) -> MetaResult<Option<Obj>> {
        loop {
            if !self.step()? {
                return Ok(None);
            }
            if let Some(r) = &self.result {
                return Ok(Some(r.clone()));
            }
        }
    }
}

/// `hasUnusedArguments type`.
fn has_unused_arguments(e: &Expr) -> bool {
    match e.view() {
        ExprView::ForallE { body, .. } => {
            (unsafe { lean_expr_has_loose_bvar(body.as_raw(), lean_box(0)) } == 0)
                || has_unused_arguments(body)
        }
        _ => false,
    }
}

/// `Format.line` with no infos (for `{Format.line}` in messages).
fn format_with_infos_line() -> Obj {
    // `{ fmt := .line, infos := {} }`.
    Obj::ctor(0, [Obj::boxed(1), Obj::boxed(0)], 0)
}

/// `SynthInstance.main type maxResultSize`.
pub fn main(m: MetaM, ty: Expr, max_result_size: usize) -> MetaResult<Option<Obj>> {
    m.core.with_curr_heartbeats(|core| {
        m.with_core(core, |m| {
            let mvar = mk_fresh_expr_mvar(m, Some(ty.clone()))?;
            let key = mk_table_key(m, &ty);
            let mut s = Synth {
                m,
                max_result_size,
                max_heartbeats: nat(get_max_heartbeats(m.options())),
                result: None,
                generator_stack: Vec::new(),
                resume_stack: Vec::new(),
                table: HashMap::new(),
            };
            let action = (|| {
                let mctx = m.mctx();
                s.new_subgoal(mctx, key, mvar, Waiter::Root)?;
                s.synth()
            })();
            m.core.try_catch_runtime(action, |ex| {
                if ex.is_runtime() {
                    let diag: MessageData = global(unsafe { l_Lean_useDiagnosticMsg });
                    throw_error(
                        m,
                        m!(
                            "failed to synthesize",
                            indent_expr(&ty),
                            "\n",
                            ex.to_message_data(),
                            diag
                        ),
                    )
                } else {
                    Err(ex)
                }
            })
        })
    })
}

#[allow(dead_code)]
fn unused(_: CoreResult<()>, _: &MessageData) {
    let _ = message::of_str;
}

// ---------------------------------------------------------------------------------------------
// The entry points: `synthInstanceCore?` (preprocessing, the cache with its recorded
// dependencies, the search) and its wrappers. The cache helpers still run Lean's compiled code.

unsafe extern "C" {
    static l_Lean_Meta_synthInstance_maxSize: O;
    static l_Lean_Meta_debug_synthInstance_checkCacheHits: O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_cacheValue_x3f___boxed(
        kind: O,
        abst: O,
        result: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_panicCacheHitDiffers___boxed(
        msg: O,
        w: O,
    ) -> O;
    fn l_Lean_MessageData_toString___boxed(msg: O, w: O) -> O;
    fn l_Lean_Options_setBool___boxed(o: O, k: O, v: O) -> O;
    fn lean_expr_dbg_to_string(e: O) -> O;
    static l___private_Lean_Meta_SynthInstance_0__Lean_Meta_synthInstanceConfig: O;
    static l_Lean_Meta_instanceExtension: O;
    static l_Lean_Meta_isDefEqStuckExceptionId: O;
    fn l_Lean_getRecordedOption___at___00Lean_Meta_synthInstanceCore_x3f_spec__4(
        opt: O,
        cctx: O,
        cst: O,
    ) -> O;
    fn l_Lean_Environment_trackedGen(env: O) -> O;
    fn l_Lean_Environment_markRecordingStart(env: O) -> O;
    fn l_Lean_Environment_setRecordingDeps(env: O, b: u8) -> O;
    fn l_Lean_Meta_Config_toConfigWithKey(cfg: O) -> O;
    fn l_Lean_recordExtGenAccess___redArg___boxed(ext: O, cctx: O, cst: O, w: O) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_preprocess___boxed(
        t: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_preprocessOutParam___boxed(
        t: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_applyAbstractResult_x3f___boxed(
        t: O,
        r: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_applyCachedAbstractResult_x3f___boxed(
        t: O,
        r: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_findCachedResult_x3f___boxed(
        k: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_insertCacheEntry___boxed(
        k: O,
        e: O,
        persist: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_SynthNorm_normalizeContext_x3f___boxed(
        t: O,
        li: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_Meta_cacheResult___boxed(
        key: O,
        raw: O,
        norm: O,
        log: O,
        kind: O,
        abst: O,
        res: O,
        a: O,
        b: O,
        c: O,
        d: O,
        w: O,
    ) -> O;
    fn l___private_Lean_Meta_SynthInstance_0__Lean_RecordedDeps_mergeInto(child: O, parent: O)
    -> O;
}

slean_leanobj::static_name!(C_CACHE = "Meta.synthInstance.cache");

fn opt<T: Handle>(x: Option<T>) -> lean_abi::Option<T> {
    match x {
        None => lean_abi::Option::none(),
        Some(v) => lean_abi::Option::some(v),
    }
}

/// `toMessageData (o : Option Expr)`: `<not-available>` for `none`.
fn opt_expr_message(o: &Option<Expr>) -> MessageData {
    match o {
        None => message::of_str("<not-available>"),
        Some(e) => message::of_expr(e),
    }
}

/// `PreprocessKind.noMVars`.
const KIND_NO_MVARS: u8 = 0;

/// `synthInstanceCore? type maxResultSize?`.
pub fn synth_instance_core(
    m: MetaM,
    ty: Expr,
    max_result_size: Option<usize>,
) -> MetaResult<Option<Expr>> {
    let max_result_size = match max_result_size {
        Some(n) => n,
        None => {
            let v: Obj = m.core.run(|c, s| unsafe {
                l_Lean_getRecordedOption___at___00Lean_Meta_synthInstanceCore_x3f_spec__4(
                    l_Lean_Meta_synthInstance_maxSize,
                    c,
                    s,
                )
            })?;
            v.unbox()
        }
    };
    let parent_recording = m.core.context().is_recording_deps();
    let base = m.options().clone();
    let env = m.env();
    let mut parent_deps = None;
    m.core.modify(|s| {
        parent_deps = Some(s.recorded_deps().clone());
        let tracked: Nat = unsafe { own(l_Lean_Environment_trackedGen(env.clone().into_raw())) };
        let deps = lean_abi::lean::core_m::RecordedDeps::mk(
            Array::empty(),
            base.clone(),
            Array::empty(),
            tracked,
            env.decl_change_log().size().clone(),
            env.const_gen().clone(),
        );
        let env2 = unsafe {
            own(l_Lean_Environment_setRecordingDeps(
                l_Lean_Environment_markRecordingStart(env.clone().into_raw()),
                1,
            ))
        };
        s.with_recorded_deps(deps).with_env(env2)
    });
    let parent_deps = parent_deps.unwrap();
    let r = synth_instance_core_body(m, &ty, max_result_size, parent_recording);
    // `finally`.
    m.core.modify(|s| {
        let env = unsafe {
            own(l_Lean_Environment_setRecordingDeps(
                s.env().clone().into_raw(),
                parent_recording as u8,
            ))
        };
        let deps = if parent_recording {
            unsafe {
                own(
                    l___private_Lean_Meta_SynthInstance_0__Lean_RecordedDeps_mergeInto(
                        s.recorded_deps().clone().into_raw(),
                        parent_deps.clone().into_raw(),
                    ),
                )
            }
        } else {
            parent_deps.clone()
        };
        s.with_env(env).with_recorded_deps(deps)
    });
    r
}

fn synth_instance_core_body(
    m: MetaM,
    ty: &Expr,
    max_result_size: usize,
    parent_recording: bool,
) -> MetaResult<Option<Expr>> {
    let cctx = m.core.context().clone().with_is_recording_deps(true);
    m.core.with_context(&cctx, |core| {
        m.with_core(core, |m| {
            let cls = sname(C_SYNTH.get());
            with_trace_node(
                m,
                &cls,
                option_trace_result,
                |_| Ok(m!(m.instantiate_mvars(ty.clone()))),
                || {
                    let cfg: Obj = global(unsafe {
                        l___private_Lean_Meta_SynthInstance_0__Lean_Meta_synthInstanceConfig
                    });
                    let keyed = unsafe { own(l_Lean_Meta_Config_toConfigWithKey(cfg.into_raw())) };
                    let ctx = m
                        .context()
                        .clone()
                        .with_keyed_config(keyed)
                        .with_in_type_class_resolution(true);
                    m.with_context(&ctx, |m| {
                        synth_instance_search(m, ty.clone(), max_result_size, parent_recording)
                    })
                },
                true,
                "",
            )
        })
    })
}

fn synth_instance_search(
    m: MetaM,
    ty: Expr,
    max_result_size: usize,
    parent_recording: bool,
) -> MetaResult<Option<Expr>> {
    let local_insts = m.local_instances().clone();
    let ty = m.instantiate_mvars(ty);
    let pre: Obj = m.run_boxed(|[a, b, c, d]| unsafe {
        l___private_Lean_Meta_SynthInstance_0__Lean_Meta_preprocess___boxed(
            ty.into_raw(),
            a,
            b,
            c,
            d,
            lean_box(0),
        )
    })?;
    let ty: Expr = unsafe { pre.field::<Expr>(0) }.clone();
    let cache_key_type: Expr = unsafe { pre.field::<Expr>(1) }.clone();
    let kind: u8 = unsafe { pre.scalar::<u8>(2 * 8) };
    let ext: Obj = unsafe {
        let se = l_Lean_Meta_instanceExtension;
        let pext = lean_ctor_get(se, 1);
        let e = lean_ctor_get(pext, 0);
        lean_inc(e);
        own(e)
    };
    m.core.run(|c, s| unsafe {
        lean_inc(c);
        lean_inc(s);
        l_Lean_recordExtGenAccess___redArg___boxed(ext.into_raw(), c, s, lean_box(0))
    })?;
    let tracing = is_tracing_enabled_for(m.core, &sname(C_SYNTH.get()));
    let exporting = unsafe { lean_ctor_get_uint8(m.env().as_raw(), 13 * 8) } != 0;
    let raw_key = lean_abi::lean::meta::basic::SynthInstanceCacheKey::mk(
        local_insts.clone(),
        cache_key_type.clone(),
        m.context().synth_pending_depth().clone(),
        nat(max_result_size),
        m.core.context().option_flags(),
        tracing,
        exporting,
        Array::empty(),
    );
    let raw_entry: Obj = m.run_boxed(|[a, b, c, d]| unsafe {
        l___private_Lean_Meta_SynthInstance_0__Lean_Meta_findCachedResult_x3f___boxed(
            raw_key.clone().into_raw(),
            a,
            b,
            c,
            d,
            lean_box(0),
        )
    })?;
    let norm: Obj = if !raw_entry.is_scalar() || kind != KIND_NO_MVARS {
        Obj::boxed(0)
    } else {
        m.run_boxed(|[a, b, c, d]| unsafe {
            l___private_Lean_Meta_SynthInstance_0__Lean_Meta_SynthNorm_normalizeContext_x3f___boxed(
                cache_key_type.clone().into_raw(),
                local_insts.clone().into_raw(),
                a,
                b,
                c,
                d,
                lean_box(0),
            )
        })?
    };
    // `SynthNorm.Context`: `{ normType, canonLocalInsts, fvarTypes, idx2fvar }`.
    let cache_key = if norm.is_scalar() {
        raw_key.clone()
    } else {
        let c: &Obj = unsafe { norm.field(0) };
        raw_key
            .clone()
            .with_local_insts(unsafe { c.field::<Array<LocalInstance>>(1) }.clone())
            .with_type(unsafe { c.field::<Expr>(0) }.clone())
            .with_norm_f_var_types(unsafe { c.field::<Array<Expr>>(2) }.clone())
    };
    let run_search = |m: MetaM| -> MetaResult<Option<Obj>> {
        m.with_new_mctx_depth(true, |m| {
            let t = if kind == 1 {
                ty.clone()
            } else {
                m.run_boxed(|[a, b, c, d]| unsafe {
                    l___private_Lean_Meta_SynthInstance_0__Lean_Meta_preprocessOutParam___boxed(
                        ty.clone().into_raw(),
                        a,
                        b,
                        c,
                        d,
                        lean_box(0),
                    )
                })
                .map(|o| unsafe { own::<Expr>(o.into_raw()) })?
            };
            main(m, t, max_result_size)
        })
    };
    let entry: Obj = if norm.is_scalar() {
        raw_entry
    } else {
        let c: Obj = unsafe { norm.field::<Obj>(0) }.clone();
        let found: Obj = m.run_boxed(|[a, b, cc, d]| unsafe {
            l___private_Lean_Meta_SynthInstance_0__Lean_Meta_findCachedResult_x3f___boxed(
                cache_key.clone().into_raw(),
                a,
                b,
                cc,
                d,
                lean_box(0),
            )
        })?;
        if found.is_scalar() {
            found
        } else {
            // `{ entry with result? := entry.result?.map fun r => { r with expr := r.expr.instantiateRev c.idx2fvar } }`.
            let e: &Obj = unsafe { found.field(0) };
            let res: &Obj = unsafe { e.field(1) };
            let res2 = if res.is_scalar() {
                res.clone()
            } else {
                let r: &Obj = unsafe { res.field(0) };
                let idx2fvar: &Array<Expr> = unsafe { c.field(3) };
                let ex = instantiate_rev(unsafe { r.field::<Expr>(2) }, idx2fvar);
                let r2 = Obj::ctor(
                    0,
                    [
                        unsafe { r.field::<Obj>(0) }.clone(),
                        unsafe { r.field::<Obj>(1) }.clone(),
                        lean_abi::obj::into_obj(ex),
                    ],
                    0,
                );
                Obj::ctor(1, [r2], 0)
            };
            let entry2 = Obj::ctor(0, [unsafe { e.field::<Obj>(0) }.clone(), res2], 0);
            m.run_boxed(|[a, b, cc, d]| unsafe {
                l___private_Lean_Meta_SynthInstance_0__Lean_Meta_insertCacheEntry___boxed(
                    raw_key.clone().into_raw(),
                    entry2.clone().into_raw(),
                    lean_box(0),
                    a,
                    b,
                    cc,
                    d,
                    lean_box(0),
                )
            })?;
            Obj::ctor(1, [entry2], 0)
        }
    };
    let cache_cls = sname(C_CACHE.get());
    let synth_cls = sname(C_SYNTH.get());
    if !entry.is_scalar() {
        let entry: Obj = unsafe { entry.field::<Obj>(0) }.clone();
        if is_tracing_enabled_for(m.core, &cache_cls) {
            add_trace(m, &cache_cls, m!("cached: ", ty))?;
        }
        if parent_recording {
            let deps: Obj = unsafe { entry.field::<Obj>(0) }.clone();
            m.core.modify(|s| {
                let merged = unsafe {
                    own(
                        l___private_Lean_Meta_SynthInstance_0__Lean_RecordedDeps_mergeInto(
                            deps.clone().into_raw(),
                            s.recorded_deps().clone().into_raw(),
                        ),
                    )
                };
                s.with_recorded_deps(merged)
            });
        }
        check_hit(m, &ty, kind, unsafe { entry.field::<Obj>(1) }, &run_search)?;
        let result: Obj = m.run_boxed(|[a, b, c, d]| unsafe {
            l___private_Lean_Meta_SynthInstance_0__Lean_Meta_applyCachedAbstractResult_x3f___boxed(
                ty.clone().into_raw(),
                entry.field::<Obj>(1).clone().into_raw(),
                a,
                b,
                c,
                d,
                lean_box(0),
            )
        })?;
        let result: Option<Expr> = unsafe { own::<lean_abi::Option<Expr>>(result.into_raw()) }
            .get()
            .cloned();
        if is_tracing_enabled_for(m.core, &synth_cls) {
            add_trace(
                m,
                &synth_cls,
                m!("result ", opt_expr_message(&result), " (cached)"),
            )?;
        }
        return Ok(result);
    }
    if is_tracing_enabled_for(m.core, &cache_cls) {
        add_trace(m, &cache_cls, m!("new: ", ty))?;
    }
    let abst = run_search(m)?;
    let abst_obj = opt(abst);
    let result: Obj = m.run_boxed(|[a, b, c, d]| unsafe {
        l___private_Lean_Meta_SynthInstance_0__Lean_Meta_applyAbstractResult_x3f___boxed(
            ty.clone().into_raw(),
            abst_obj.clone().into_raw(),
            a,
            b,
            c,
            d,
            lean_box(0),
        )
    })?;
    let result_opt: Option<Expr> =
        unsafe { own::<lean_abi::Option<Expr>>(result.clone().into_raw()) }
            .get()
            .cloned();
    if is_tracing_enabled_for(m.core, &synth_cls) {
        add_trace(m, &synth_cls, m!("result ", opt_expr_message(&result_opt)))?;
    }
    let log = m.core.state().recorded_deps().clone();
    m.run_boxed(|[a, b, c, d]| unsafe {
        l___private_Lean_Meta_SynthInstance_0__Lean_Meta_cacheResult___boxed(
            cache_key.into_raw(),
            raw_key.into_raw(),
            norm.into_raw(),
            log.into_raw(),
            lean_box(kind as usize),
            abst_obj.into_raw(),
            result.into_raw(),
            a,
            b,
            c,
            d,
            lean_box(0),
        )
    })?;
    Ok(result_opt)
}

/// `synthInstance? type maxResultSize?`.
pub fn synth_instance_opt(
    m: MetaM,
    ty: Expr,
    max_result_size: Option<usize>,
) -> MetaResult<Option<Expr>> {
    // `profileitM Exception "typeclass inference" (← getOptions) (decl := type.getAppFn.constName?.getD .anonymous)`.
    let opts = m.options().clone();
    if unsafe { lean_get_profiler(opts.clone().into_raw()) } == 0 {
        return synth_instance_core(m, ty, max_result_size);
    }
    let decl: Name = match ty.get_app_fn().view() {
        ExprView::Const { decl_name, .. } => decl_name.clone(),
        _ => unsafe { own(lean_box(0)) },
    };
    let [c, s, cc, cs] = m.abi_args();
    // `fun _ => unsafeEIO act`: an `Except Exception (Option Expr)`.
    let f = slean_core::closure::rust_closure(
        1,
        Box::new(move |_| {
            let m = unsafe { meta_m(&c, &s, &cc, &cs) };
            match synth_instance_core(m, ty.clone(), max_result_size) {
                Ok(v) => Obj::ctor(1, [lean_abi::obj::into_obj(opt(v))], 0).into_raw(),
                Err(e) => Obj::ctor(0, [lean_abi::obj::into_obj(e)], 0).into_raw(),
            }
        }),
    );
    let category = string("typeclass inference");
    let r: Obj = unsafe {
        own(lean_profileit(
            category.as_raw(),
            opts.as_raw(),
            f.into_raw(),
            decl.into_raw(),
        ))
    };
    let v: Obj = unsafe { r.field::<Obj>(0) }.clone();
    if r.tag() == 1 {
        Ok(unsafe { own::<lean_abi::Option<Expr>>(v.into_raw()) }
            .get()
            .cloned())
    } else {
        Err(unsafe { own(v.into_raw()) })
    }
}

unsafe extern "C" {
    fn lean_profileit(category: O, opts: O, f: O, decl: O) -> O;
    fn lean_get_profiler(opts: O) -> u8;
}

/// `catchInternalId isDefEqStuckExceptionId x h`.
fn catch_def_eq_stuck<T>(r: MetaResult<T>, h: impl FnOnce() -> MetaResult<T>) -> MetaResult<T> {
    match r {
        Err(e) if e.is_internal(&global(unsafe { l_Lean_Meta_isDefEqStuckExceptionId })) => h(),
        r => r,
    }
}

/// `trySynthInstance type maxResultSize?`: `LOption` (`some r`, `none`, `undef` when stuck).
pub fn try_synth_instance(m: MetaM, ty: Expr, max_result_size: Option<usize>) -> MetaResult<Obj> {
    let r = synth_instance_opt(m, ty, max_result_size).map(|o| match o {
        Some(e) => Obj::ctor(1, [lean_abi::obj::into_obj(e)], 0),
        None => Obj::boxed(0),
    });
    catch_def_eq_stuck(r, || Ok(Obj::boxed(2)))
}

/// `throwFailedToSynthesize type`.
pub fn throw_failed_to_synthesize<T>(m: MetaM, ty: &Expr) -> MetaResult<T> {
    let diag: MessageData = global(unsafe { l_Lean_useDiagnosticMsg });
    throw_error(m, m!("failed to synthesize", indent_expr(ty), diag))
}

/// `synthInstance type maxResultSize?`.
pub fn synth_instance(m: MetaM, ty: Expr, max_result_size: Option<usize>) -> MetaResult<Expr> {
    let r = match synth_instance_opt(m, ty.clone(), max_result_size) {
        Ok(Some(e)) => Ok(e),
        Ok(None) => throw_failed_to_synthesize(m, &ty),
        Err(e) => Err(e),
    };
    catch_def_eq_stuck(r, || throw_failed_to_synthesize(m, &ty))
}

/// `toString e` for an expression (`Expr.dbgToString`).
fn expr_to_string(e: &Expr) -> String {
    let s: lean_abi::Str = unsafe { own(lean_expr_dbg_to_string(e.as_raw())) };
    s.as_str().to_string()
}

/// `fmt` in `checkHit`: `none` or the result's expression.
fn fmt_abst(r: &Obj) -> String {
    if r.is_scalar() {
        "none".to_string()
    } else {
        expr_to_string(unsafe { r.field::<Obj>(0).field::<Expr>(2) })
    }
}

/// `a.numMVars == b.numMVars && a.paramNames == b.paramNames && a.expr == b.expr` on two
/// `AbstractMVarsResult`s.
fn abst_eq(a: &Obj, b: &Obj) -> bool {
    unsafe {
        let (pa, pb) = (a.field::<Array<Name>>(0), b.field::<Array<Name>>(0));
        a.field::<Array<Expr>>(1).len() == b.field::<Array<Expr>>(1).len()
            && pa.len() == pb.len()
            && (0..pa.len()).all(|i| {
                lean_name_eq(pa.get(i).unwrap().as_raw(), pb.get(i).unwrap().as_raw()) != 0
            })
            && a.field::<Expr>(2).eqv(b.field::<Expr>(2))
    }
}

/// `checkHit served?` in `synthInstanceCore?`: with `debug.synthInstance.checkCacheHits`, recompute
/// a served cache entry (state changes discarded, heartbeats not charged) and panic when it differs.
fn check_hit(
    m: MetaM,
    ty: &Expr,
    kind: u8,
    served: &Obj,
    run_search: &dyn Fn(MetaM) -> MetaResult<Option<Obj>>,
) -> MetaResult<()> {
    let opt = unsafe { l_Lean_Meta_debug_synthInstance_checkCacheHits };
    let name = unsafe { lean_ctor_get(opt, 0) };
    // `Lean.Option α` is polymorphic: `defValue` is boxed.
    let default = unsafe { lean_unbox(lean_ctor_get(opt, 1)) } != 0;
    if !slean_core::trace::get_bool(m.options(), name, default) {
        return Ok(());
    }
    let heartbeats = unsafe { lean_io_get_num_heartbeats() };
    let saved = m.save_state()?;
    let attempt = m.core.with_curr_heartbeats(|core| {
        m.with_core(core, |m| {
            let abst = m.core.with_options_unrestricted(
                |o| unsafe {
                    lean_inc(name);
                    own(l_Lean_Options_setBool___boxed(
                        o.into_raw(),
                        name,
                        lean_box(0),
                    ))
                },
                |core| m.with_core(core, run_search),
            )?;
            let abst = opt_obj(abst);
            let applied = m.run_boxed(|[a, b, c, d]| unsafe {
                l___private_Lean_Meta_SynthInstance_0__Lean_Meta_applyAbstractResult_x3f___boxed(
                    ty.clone().into_raw(),
                    abst.clone().into_raw(),
                    a,
                    b,
                    c,
                    d,
                    lean_box(0),
                )
            });
            let value = applied.map(|r| unsafe {
                own::<Obj>(
                    l___private_Lean_Meta_SynthInstance_0__Lean_Meta_cacheValue_x3f___boxed(
                        lean_box(kind as usize),
                        abst.clone().into_raw(),
                        r.into_raw(),
                    ),
                )
            });
            m.core.try_catch(value, |ex| {
                if unsafe { lean_ptr_tag(ex.as_raw()) } == 1 {
                    Ok(served.clone())
                } else {
                    Err(ex)
                }
            })
        })
    });
    let fresh: Result<Obj, String> = match m.core.try_catch(attempt.map(Ok), |ex| {
        let msg: lean_abi::Str = unsafe {
            own(l_Lean_MessageData_toString___boxed(
                ex.to_message_data().into_raw(),
                lean_box(0),
            ))
        };
        Ok(Err(format!("exception: {}", msg.as_str())))
    }) {
        Ok(f) => f,
        Err(ex) => {
            m.restore(&saved)?;
            return Err(ex);
        }
    };
    m.restore(&saved)?;
    unsafe { lean_dec(lean_io_set_heartbeats(heartbeats)) };
    let mismatch = match &fresh {
        Err(e) => Some(e.clone()),
        Ok(a) if a.is_scalar() && served.is_scalar() => None,
        Ok(a) if !a.is_scalar() && !served.is_scalar() => {
            if abst_eq(unsafe { a.field(0) }, unsafe { served.field(0) }) {
                None
            } else {
                Some(fmt_abst(a))
            }
        }
        Ok(r) => Some(fmt_abst(r)),
    };
    if let Some(fresh) = mismatch {
        let msg = format!(
            "type class resolution cache hit differs from recomputation for\n  {}\ncached: {}\nrecomputed: {}\na dependency of the entry was not recorded",
            expr_to_string(ty),
            fmt_abst(served),
            fresh
        );
        unsafe {
            lean_dec(
                l___private_Lean_Meta_SynthInstance_0__Lean_Meta_panicCacheHitDiffers___boxed(
                    string(&msg).into_raw(),
                    lean_box(0),
                ),
            )
        };
    }
    Ok(())
}

fn opt_obj(x: Option<Obj>) -> Obj {
    match x {
        None => Obj::boxed(0),
        Some(v) => Obj::ctor(1, [v], 0),
    }
}
