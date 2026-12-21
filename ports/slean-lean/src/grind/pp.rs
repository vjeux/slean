//! Port of Lean v4.38.0-rc2's `src/Lean/Meta/Tactic/Grind/PP.lean`: the goal printers. The E-node
//! printers (`Goal.ppENodeRef`, `ppENodeRef`, `ppENodeDeclValue`, `ppENodeDecl`), `Goal.ppState`,
//! `ppGoals`, `ppExprArray`, the support-term filter (`isArithOfCastLike`, `isSupportApp`),
//! `ppEqc`, and the diagnostics report (`ppEqcs`, the E-matching patterns, cutsat's assignment
//! (`Arith.Cutsat.pp?`), the solvers' reports, the thresholds, the case analyses,
//! `goalDiagToMessageData`, `goalToMessageData`).
//!
//! The private `M := ReaderT Goal (StateT (Array MessageData) MetaM)` is a `Vec` of messages
//! passed along with the goal. Trace nodes are built as Lean builds them (`TraceData` defaults,
//! the `cls` and `collapsed` flags).
//!
//! Safe code over MetaM and lean-types views; entries from export!.

use crate::core::rt::message::{of_expr, of_str};
use crate::grind::handles::Res;
use crate::m;
use crate::meta::basic::MetaOps;
use crate::meta::expr_match::safe::app_args;
use crate::name;
use lean_obj::{LArray, LString, Nat, Value};
use lean_types::init::data::rat::basic::{Rat, RatApi};
use lean_types::init::grind::config::{Config, ConfigApi};
use lean_types::init::prelude::Name;
use lean_types::lean::data::persistent_array::PersistentArray;
use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
use lean_types::lean::expr::{Expr, ExprView};
use lean_types::lean::message::{MessageData, MessageDataApi, TraceData, TraceDataApi};
use lean_types::lean::meta::sym::expr_ptr::{ExprPtr, ExprPtrApi};
use lean_types::lean::meta::tactic::grind::extension::{EMatchTheorem, EMatchTheoremApi};
use lean_types::lean::meta::tactic::grind::types::{
    CaseTraceApi, EMatchStateApi, ENode, ENodeApi, Goal, GoalApi, GoalStateApi, SplitStateApi,
};
use lean_types::monad::{GoalM, MetaM};
use lean_types::prelude::*;
use lean_types::{List, Option as LOption};
use slean_rt::containers::persistent_array::PersistentArrayExt;
use slean_rt::containers::phash_map::PersistentHashMapExt;

name! {
    NODE_DEF = "Lean.Grind.node_def",
    NESTED_DECIDABLE = "Lean.Grind.nestedDecidable",
    LEFT_INV = "Lean.Grind.leftInv",
    ITE = "ite",
    DITE = "dite",
    CAST = "cast",
    HADD = "HAdd.hAdd",
    HSUB = "HSub.hSub",
    HMUL = "HMul.hMul",
    HDIV = "HDiv.hDiv",
    HMOD = "HMod.hMod",
    HPOW = "HPow.hPow",
    NEG = "Neg.neg",
    OF_NAT = "OfNat.ofNat",
    CLS_EQC = "eqc",
    CLS_PROP = "prop",
    CLS_THM = "thm",
    CLS_EMATCH = "ematch",
    CLS_ASSIGN = "assign",
    CLS_CUTSAT = "cutsat",
    CLS_LIMIT = "limit",
    CLS_LIMITS = "limits",
    CLS_CASES = "cases",
    CLS_FACTS = "facts",
    CLS_SKIPPED = "skipped",
    CLS_GRIND = "grind",
}

/// `.trace { cls, collapsed } msg children` (the other `TraceData` fields at their defaults).
/// `Array Sym.Arith.CommRing`.
type Rings = LArray<lean_types::lean::meta::sym::arith::types::CommRing>;

fn trace_node(
    cls: &Name,
    collapsed: bool,
    msg: MessageData,
    children: Vec<MessageData>,
) -> MessageData {
    let data = TraceData::mk(
        cls.clone(),
        LOption::none(),
        0.0,
        0.0,
        collapsed,
        LString::new(""),
    );
    MessageData::trace(data, msg, LArray::from_vec(children))
}

/// `toTraceElem e cls`.
fn to_trace_elem(e: &Expr, cls: &Name) -> MessageData {
    trace_node(cls, true, of_expr(e), Vec::new())
}

fn compose(a: MessageData, b: MessageData) -> MessageData {
    MessageData::compose(a, b)
}

fn find_enode(goal: &Goal, e: &Expr) -> Option<ENode> {
    let map = PersistentHashMap::<ExprPtr, ENode>::cast_ref(goal.to_goal_state().enode_map());
    map.find(&ExprPtr::mk(e.clone())).cloned()
}

/// `Goal.getENode goal e`.
fn goal_get_enode(m: &mut MetaM<'_>, goal: &Goal, e: &Expr) -> Res<ENode> {
    crate::grind::goal_types::goal_get_enode(m, goal, e.clone())
}

/// `Goal.ppENodeRef goal e`: `e` as `#n` (its E-node index, through `Grind.node_def`).
pub fn goal_pp_enode_ref(m: &mut MetaM<'_>, goal: &Goal, e: &Expr) -> Res<MessageData> {
    let Some(n) = find_enode(goal, e) else {
        return Ok(of_str("_"));
    };
    let ty = crate::grind::meta_calls::infer_type(m, e.clone())?;
    let u = crate::grind::meta_calls::get_level(m, ty.clone())?;
    let c = Expr::r#const(NODE_DEF.get().clone(), List::from_vec(vec![u]));
    let d = [
        crate::sym::arith::to_expr::nat_to_expr(n.idx()),
        ty,
        e.clone(),
    ]
    .into_iter()
    .fold(c, Expr::app);
    Ok(m!(d))
}

/// `ppENodeRef e`.
#[lean_obj::lean_export("Lean.Meta.Grind.ppENodeRef", boxed, red_arg(x0, x1 borrowed, x7 borrowed, x8 borrowed, x9 borrowed, x10 borrowed, void), red_arg_boxed)]
pub fn pp_enode_ref(g: &mut GoalM<'_>, e: Expr) -> Res<MessageData> {
    let goal = crate::grind::handles::get_goal(g);
    goal_pp_enode_ref(crate::grind::handles::meta(g), &goal, &e)
}

/// `Goal.ppENodeDeclValue goal e` (private): an application with its arguments as references.
fn goal_pp_enode_decl_value(m: &mut MetaM<'_>, goal: &Goal, e: &Expr) -> Res<MessageData> {
    if matches!(e.view(), ExprView::App { .. })
        && !crate::meta::lit_values::exports::is_lit_value(m, e.clone())?
    {
        let mut args = Vec::new();
        let mut f = e;
        while let ExprView::App { r#fn, arg } = f.view() {
            args.push(arg.clone());
            f = r#fn;
        }
        args.reverse();
        let mut r = if matches!(f.view(), ExprView::Const { .. }) {
            m!(f.clone())
        } else {
            goal_pp_enode_ref(m, goal, f)?
        };
        for arg in &args {
            let a = goal_pp_enode_ref(m, goal, arg)?;
            r = compose(compose(r, of_str(" ")), a);
        }
        Ok(r)
    } else {
        let f = crate::meta::basic_misc::exports::pp_expr(m, e.clone())?;
        Ok(crate::core::rt::message::of_format(f))
    }
}

fn grind_debug(m: &mut MetaM<'_>) -> bool {
    let (name, default) = crate::core::rt::imports::bool_option(
        crate::lean_globals::lean::meta::tactic::grind::types::DEBUG.get(),
    );
    let opts = m.inner().ctx().to_cold().options().clone();
    crate::core::rt::options::get_bool(&opts, &name, default)
}

/// `Goal.ppENodeDecl goal e` (private): `#n := value`, its root, flags and target.
fn goal_pp_enode_decl(m: &mut MetaM<'_>, goal: &Goal, e: &Expr) -> Res<MessageData> {
    let a = goal_pp_enode_ref(m, goal, e)?;
    let b = goal_pp_enode_decl_value(m, goal, e)?;
    let mut r = m!(a, " := ", b);
    let n = goal_get_enode(m, goal, e)?;
    if !e.ptr_eq(n.root()) {
        let root = goal_pp_enode_ref(m, goal, n.root())?;
        r = compose(r, m!(" ↦ ", root));
    }
    if n.interpreted() {
        r = compose(r, of_str(", [val]"));
    }
    if n.ctor() {
        r = compose(r, of_str(", [ctor]"));
    }
    if grind_debug(m) {
        if let Some(target) = find_enode(goal, e).and_then(|n| n.target_q().get().cloned()) {
            let t = goal_pp_enode_ref(m, goal, &target)?;
            r = compose(r, m!(" ↝ ", t));
        }
    }
    Ok(r)
}

fn goal_exprs(goal: &Goal) -> Vec<Expr> {
    let a = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().exprs());
    (0..PersistentArrayExt::size(a))
        .filter_map(|i| a.get(i).cloned())
        .collect()
}

/// `Goal.ppState goal`: the E-nodes and the nontrivial equivalence classes.
pub fn goal_pp_state(m: &mut MetaM<'_>, goal: &Goal) -> Res<MessageData> {
    let mut r = m!("Goal:");
    for e in goal_exprs(goal) {
        let node = goal_get_enode(m, goal, &e)?;
        let d = goal_pp_enode_decl(m, goal, node.self_())?;
        r = compose(compose(r, of_str("\n")), d);
    }
    for eqc in crate::grind::split_info::goal_get_eqcs(goal, true).iter() {
        if eqc.len() > 1 {
            let mut refs = Vec::new();
            for e in eqc.iter() {
                refs.push(goal_pp_enode_ref(m, goal, e)?);
            }
            let joined =
                crate::data::vocab::message::message_join_sep(List::from_vec(refs), of_str(", "));
            r = compose(
                compose(compose(compose(r, of_str("\n")), of_str("{")), joined),
                of_str("}"),
            );
        }
    }
    Ok(r)
}

/// `ppGoals goals`.
pub fn pp_goals(m: &mut MetaM<'_>, goals: &List<Goal>) -> Res<MessageData> {
    let mut r = m!("");
    for goal in goals.iter() {
        let s = goal_pp_state(m, goal)?;
        r = compose(
            compose(
                r,
                crate::core::rt::message::of_format(
                    lean_types::init::data::format::basic::Format::line(),
                ),
            ),
            s,
        );
    }
    Ok(r)
}

/// `ppExprArray cls header es clsElem collapsed`.
pub fn pp_expr_array(
    cls: &Name,
    header: &str,
    es: &[Expr],
    cls_elem: &Name,
    collapsed: bool,
) -> MessageData {
    let children = es.iter().map(|e| to_trace_elem(e, cls_elem)).collect();
    trace_node(cls, collapsed, of_str(header), children)
}

/// The `Result` of `isArithOfCastLike.go`.
#[derive(Clone, Copy, PartialEq)]
enum ArithRes {
    Num,
    Cast,
    No,
}

fn and(a: ArithRes, b: ArithRes) -> ArithRes {
    match (a, b) {
        (ArithRes::No, _) | (_, ArithRes::No) => ArithRes::No,
        (ArithRes::Cast, _) | (_, ArithRes::Cast) => ArithRes::Cast,
        _ => ArithRes::Num,
    }
}

fn arith_go(e: &Expr) -> ArithRes {
    for n in [HADD.get(), HSUB.get(), HMUL.get(), HDIV.get(), HMOD.get()] {
        if let Some(a) = app_args(e, n, 6) {
            return and(arith_go(&a[4]), arith_go(&a[5]));
        }
    }
    if let Some(a) = app_args(e, HPOW.get(), 6) {
        return arith_go(&a[4]);
    }
    if let Some(a) = app_args(e, NEG.get(), 3) {
        return arith_go(&a[2]);
    }
    if app_args(e, OF_NAT.get(), 3).is_some() {
        return ArithRes::Num;
    }
    if crate::grind::cast_like::is_cast_like_app(e) {
        ArithRes::Cast
    } else {
        ArithRes::No
    }
}

/// `isArithOfCastLike e` (private): arithmetic over numerals and at least one cast.
fn is_arith_of_cast_like(e: &Expr) -> bool {
    arith_go(e) == ArithRes::Cast
}

/// `isSupportApp e`: a term printed with the supporting members of its class.
pub fn is_support_app(m: &mut MetaM<'_>, e: &Expr) -> Res<bool> {
    if is_arith_of_cast_like(e) {
        return Ok(true);
    }
    let mut f = e;
    let mut num_args = 0usize;
    while let ExprView::App { r#fn, .. } = f.view() {
        f = r#fn;
        num_args += 1;
    }
    let ExprView::Const { decl_name, .. } = f.view() else {
        return Ok(false);
    };
    let env = crate::core::rt::core_m::CoreOps::env(m.inner());
    if let Some(info) =
        crate::core::proj_fns::get_projection_fn_info_q(env.clone(), decl_name.clone()).get()
    {
        use lean_types::lean::proj_fns::ProjectionFunctionInfoApi;
        if Nat::from_u64(num_args as u64) == info.num_params().add(&Nat::small(1)) {
            let arg = crate::data::vocab::expr::app_arg_bang(e);
            if crate::meta::dec_level::exports::is_constructor_app(m, arg)? {
                return Ok(true);
            }
        }
    }
    Ok(crate::grind::cast_like::is_cast_like_decl_name(decl_name)
        || decl_name == NESTED_DECIDABLE.get()
        || decl_name == LEFT_INV.get()
        || decl_name == ITE.get()
        || decl_name == DITE.get()
        || decl_name == CAST.get()
        || crate::meta_match::match_::matcher_info::exports::is_matcher_core(
            env,
            decl_name.clone(),
        ))
}

/// `ppEqc eqc children`.
pub fn pp_eqc(eqc: &[Expr], children: Vec<MessageData>) -> MessageData {
    let sep = compose(
        of_str(","),
        crate::core::rt::message::of_format(lean_types::init::data::format::basic::Format::line()),
    );
    let elems = List::from_vec(eqc.iter().map(of_expr).collect());
    let body = compose(
        compose(
            of_str("{"),
            crate::data::vocab::message::message_join_sep(elems, sep),
        ),
        of_str("}"),
    );
    trace_node(CLS_EQC.get(), true, MessageData::group(body), children)
}

fn expr_is_true(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_true(e.clone())
}

fn expr_is_false(e: &Expr) -> bool {
    crate::data::vocab::expr2::is_false(e.clone())
}

/// `ppEqcs collapsedProps` (private).
fn pp_eqcs(
    m: &mut MetaM<'_>,
    goal: &Goal,
    out: &mut Vec<MessageData>,
    collapsed_props: bool,
) -> Res<()> {
    let mut true_eqc = None;
    let mut false_eqc = None;
    let mut regular = Vec::new();
    let mut others = Vec::new();
    for eqc in crate::grind::split_info::goal_get_eqcs(goal, true).iter() {
        let eqc: Vec<Expr> = eqc.iter().cloned().collect();
        if eqc.iter().any(expr_is_true) {
            let rest: Vec<Expr> = eqc.iter().filter(|e| !expr_is_true(e)).cloned().collect();
            if !rest.is_empty() {
                true_eqc = Some(pp_expr_array(
                    CLS_EQC.get(),
                    "True propositions",
                    &rest,
                    CLS_PROP.get(),
                    collapsed_props,
                ));
            }
        } else if eqc.iter().any(expr_is_false) {
            let rest: Vec<Expr> = eqc.iter().filter(|e| !expr_is_false(e)).cloned().collect();
            if !rest.is_empty() {
                false_eqc = Some(pp_expr_array(
                    CLS_EQC.get(),
                    "False propositions",
                    &rest,
                    CLS_PROP.get(),
                    collapsed_props,
                ));
            }
        } else if eqc.len() >= 2 {
            if crate::grind::meta_calls::is_proof(m, eqc[0].clone())? {
                continue;
            }
            let mut main = Vec::new();
            for e in &eqc {
                if !is_support_app(m, e)? {
                    main.push(e.clone());
                }
            }
            if main.len() <= 1 {
                others.push(pp_eqc(&eqc, Vec::new()));
            } else {
                let mut support = Vec::new();
                for e in &eqc {
                    if is_support_app(m, e)? {
                        support.push(e.clone());
                    }
                }
                if support.is_empty() {
                    regular.push(pp_eqc(&main, Vec::new()));
                } else {
                    regular.push(pp_eqc(&main, vec![pp_eqc(&support, Vec::new())]));
                }
            }
        }
    }
    if !others.is_empty() {
        regular.push(trace_node(CLS_EQC.get(), true, of_str("others"), others));
    }
    if let Some(t) = true_eqc {
        out.push(t);
    }
    if let Some(f) = false_eqc {
        out.push(f);
    }
    if !regular.is_empty() {
        out.push(trace_node(
            CLS_EQC.get(),
            true,
            of_str("Equivalence classes"),
            regular,
        ));
    }
    Ok(())
}

/// `ppEMatchTheorem thm` (private).
fn pp_ematch_theorem(thm: &EMatchTheorem) -> MessageData {
    let pats: Vec<MessageData> = thm
        .patterns()
        .iter()
        .map(|p| crate::grind::emt_misc::entry_pp_pattern(p.clone()))
        .collect();
    let msg = m!(
        crate::grind::theorems::pp(thm.origin().clone()),
        ": ",
        crate::core::rt::message::of_list(List::from_vec(pats))
    );
    trace_node(CLS_THM.get(), true, msg, Vec::new())
}

/// `ppActiveTheoremPatterns` (private).
fn pp_active_theorem_patterns(goal: &Goal, out: &mut Vec<MessageData>) {
    let em = goal.to_goal_state().ematch().clone();
    let mut ms = Vec::new();
    for arr in [em.thms(), em.new_thms()] {
        let a = PersistentArray::<EMatchTheorem>::cast_ref(arr);
        for i in 0..PersistentArrayExt::size(a) {
            if let Some(t) = a.get(i) {
                ms.push(pp_ematch_theorem(t));
            }
        }
    }
    if !ms.is_empty() {
        out.push(trace_node(
            CLS_EMATCH.get(),
            true,
            of_str("E-matching patterns"),
            ms,
        ));
    }
}

fn cutsat_state(
    goal: &Goal,
) -> Option<lean_types::lean::meta::tactic::grind::arith::cutsat::types::State> {
    use lean_types::lean::meta::tactic::grind::types::SolverExtensionApi;
    let id = crate::lean_globals::lean::meta::tactic::grind::arith::cutsat::types::CUTSAT_EXT
        .get()
        .id()
        .to_small()?;
    goal.to_goal_state()
        .sstates()
        .get(id)
        .cloned()
        .map(lean_types::lean::meta::tactic::grind::arith::cutsat::types::State::from_obj)
}

/// `toString (v : Rat)`: the integer, or `num/den`.
fn rat_to_string(v: &Rat) -> String {
    if *v.den() == Nat::small(1) {
        v.num().to_string()
    } else {
        format!("{}/{}", v.num(), v.den())
    }
}

/// `Arith.Cutsat.pp? goal`: cutsat's satisfying assignment, when it is complete (the assignment
/// is partial if the search was interrupted at the `liaSteps` threshold).
pub fn cutsat_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<LOption<MessageData>> {
    use lean_types::lean::meta::tactic::grind::arith::cutsat::types::StateApi;
    let Some(s) = cutsat_state(goal) else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    let nodes = PersistentHashMap::<ExprPtr, Nat>::cast_ref(s.var_map());
    if nodes.is_empty() {
        return Ok(LOption::none());
    }
    let asz = PersistentArrayExt::size(PersistentArray::<Rat>::cast_ref(s.assignment()));
    let vsz = PersistentArrayExt::size(PersistentArray::<Expr>::cast_ref(s.vars()));
    if asz < vsz {
        return Ok(LOption::none());
    }
    let model = crate::grind::arith::cutsat::model::entry_mk_model(m, goal)?;
    if model.is_empty() {
        return Ok(LOption::none());
    }
    let mut ms = Vec::new();
    for p in model.iter() {
        let (e, val) = (p.fst().clone(), p.snd().clone());
        let msg = m!(
            crate::grind::arith::util::quote_if_arith_term(e),
            " := ",
            of_str(&rat_to_string(&val))
        );
        ms.push(trace_node(CLS_ASSIGN.get(), true, msg, Vec::new()));
    }
    Ok(LOption::some(trace_node(
        CLS_CUTSAT.get(),
        true,
        of_str("Assignment satisfying linear constraints"),
        ms,
    )))
}

/// `ThresholdReached`: a `Grind.Config` threshold that a goal has reached.
pub struct ThresholdReached {
    /// Name of the `Grind.Config` field.
    pub name: &'static str,
    pub value: Nat,
    /// What the threshold bounds, e.g., `"number of case-splits"`.
    pub descr: &'static str,
}

impl ThresholdReached {
    /// `t.toConfigItem`: `` `({t.name} := {t.value})` ``.
    pub fn to_config_item(&self) -> MessageData {
        m!(
            "`(",
            of_str(self.name),
            " := ",
            of_str(&self.value.to_string()),
            ")`"
        )
    }
}

/// `getThresholdsReached goal c numBranches`: the thresholds in `c` that `goal` has reached
/// (`numBranches` the number of branches created by case-splits in the run, see
/// `Grind.State.numBranches`).
pub fn get_thresholds_reached(
    m: &mut MetaM<'_>,
    goal: &Goal,
    c: &Config,
    num_branches: &Nat,
) -> Res<Vec<ThresholdReached>> {
    let gs = goal.to_goal_state();
    let mut max_gen = Nat::small(0);
    for e in goal_exprs(goal) {
        if let Some(n) = find_enode(goal, &e) {
            if n.generation() > &max_gen {
                max_gen = n.generation().clone();
            }
        }
    }
    let mut ts = Vec::new();
    let em = gs.ematch();
    if em.num_instances() >= c.instances() {
        ts.push(ThresholdReached {
            name: "instances",
            value: c.instances().clone(),
            descr: "number of instances generated by E-matching",
        });
    }
    if em.num() >= c.ematch() {
        ts.push(ThresholdReached {
            name: "ematch",
            value: c.ematch().clone(),
            descr: "number of E-matching rounds",
        });
    }
    if num_branches >= c.branches() {
        ts.push(ThresholdReached {
            name: "branches",
            value: c.branches().clone(),
            descr: "number of branches created by case-splits",
        });
    }
    if &max_gen >= c.r#gen() {
        ts.push(ThresholdReached {
            name: "gen",
            value: c.r#gen().clone(),
            descr: "term generation",
        });
    }
    let ring = crate::grind::arith::comm_ring::pp::ring_steps_reached(goal, c);
    if crate::grind::main_run::lift_io_meta(m, ring)? {
        ts.push(ThresholdReached {
            name: "ringSteps",
            value: c.ring_steps().clone(),
            descr: "number of ring steps",
        });
    }
    use lean_types::lean::meta::tactic::grind::arith::cutsat::types::StateApi;
    let Some(cs) = cutsat_state(goal) else {
        return crate::grind::handles::panic_m(
            "PANIC at outOfBounds Init.GetElem:18:2: index out of bounds",
        );
    };
    if cs.steps() >= c.lia_steps() {
        ts.push(ThresholdReached {
            name: "liaSteps",
            value: c.lia_steps().clone(),
            descr: "number of steps performed by the `lia` solver",
        });
    }
    Ok(ts)
}

/// `ppThresholds c numBranches` (private).
fn pp_thresholds(
    m: &mut MetaM<'_>,
    goal: &Goal,
    c: &Config,
    num_branches: &Nat,
    out: &mut Vec<MessageData>,
) -> Res<()> {
    let ts = get_thresholds_reached(m, goal, c, num_branches)?;
    if !ts.is_empty() {
        let msgs = ts
            .iter()
            .map(|t| {
                trace_node(
                    CLS_LIMIT.get(),
                    true,
                    m!(
                        "maximum ",
                        of_str(t.descr),
                        " has been reached, threshold: ",
                        t.to_config_item()
                    ),
                    Vec::new(),
                )
            })
            .collect();
        out.push(trace_node(
            CLS_LIMITS.get(),
            true,
            of_str("Thresholds reached"),
            msgs,
        ));
    }
    Ok(())
}

/// `ppCasesTrace` (private).
fn pp_cases_trace(goal: &Goal, out: &mut Vec<MessageData>) {
    let tr = goal.to_goal_state().split().trace().clone();
    if tr.is_nil() {
        return;
    }
    let mut items: Vec<_> = tr.iter().cloned().collect();
    items.reverse();
    let mut msgs = Vec::new();
    for ct in items {
        let i1 = ct.i().add(&Nat::small(1));
        let head = m!(
            "[",
            of_str(&i1.to_string()),
            "/",
            of_str(&ct.num().to_string()),
            "]: ",
            ct.expr().clone()
        );
        let src = m!(
            "source: ",
            crate::grind::types_misc::split_source_to_message_data(ct.source())
        );
        msgs.push(trace_node(
            CLS_CASES.get(),
            true,
            head,
            vec![trace_node(CLS_CASES.get(), true, src, Vec::new())],
        ));
    }
    out.push(trace_node(
        CLS_CASES.get(),
        true,
        of_str("Case analyses"),
        msgs,
    ));
}

/// `goalDiagToMessageData goal config rings numBranches header collapsedMain` (`rings` the run's
/// `Sym.Arith` ring records, `numBranches` the branches its case-splits created; the goal stores
/// neither).
pub fn goal_diag_to_message_data(
    m: &mut MetaM<'_>,
    goal: &Goal,
    config: &Config,
    rings: &Rings,
    num_branches: &Nat,
    header: &str,
    collapsed_main: bool,
) -> Res<MessageData> {
    let mut out = Vec::new();
    let facts = PersistentArray::<Expr>::cast_ref(goal.to_goal_state().facts());
    let facts: Vec<Expr> = (0..PersistentArrayExt::size(facts))
        .filter_map(|i| facts.get(i).cloned())
        .collect();
    out.push(pp_expr_array(
        CLS_FACTS.get(),
        "Asserted facts",
        &facts,
        CLS_PROP.get(),
        collapsed_main,
    ));
    {
        use lean_types::lean::meta::tactic::grind::types::{
            RelevanceStateApi as _, SkippedFactApi as _,
        };
        let skipped = goal.to_goal_state().relevance().skipped().clone();
        if !skipped.is_nil() {
            let mut props: Vec<Expr> = skipped.iter().map(|f| f.prop().clone()).collect();
            props.reverse();
            out.push(pp_expr_array(
                CLS_SKIPPED.get(),
                "Irrelevant facts skipped, use `-filterFacts` to process them",
                &props,
                CLS_PROP.get(),
                true,
            ));
        }
    }
    pp_eqcs(m, goal, &mut out, collapsed_main)?;
    pp_cases_trace(goal, &mut out);
    pp_active_theorem_patterns(goal, &mut out);
    pp_cutsat(m, goal, &mut out)?;
    pp_linarith(m, goal, &mut out)?;
    pp_comm_ring(m, goal, rings, &mut out)?;
    pp_ac(m, goal, &mut out)?;
    pp_thresholds(m, goal, config, num_branches, &mut out)?;
    Ok(trace_node(CLS_GRIND.get(), false, of_str(header), out))
}

/// `goalToMessageData goal config rings numBranches`: the goal, with the diagnostics report in
/// verbose mode.
pub fn goal_to_message_data(
    m: &mut MetaM<'_>,
    goal: &Goal,
    config: &Config,
    rings: &Rings,
    num_branches: &Nat,
) -> Res<MessageData> {
    let mvar_id = goal.mvar_id().clone();
    m.with_mvar_context(&mvar_id, |m| {
        if config.verbose() {
            let gm = goal_diag_to_message_data(
                m,
                goal,
                config,
                rings,
                num_branches,
                "Goal diagnostics",
                true,
            )?;
            let r = m!(MessageData::of_goal(goal.mvar_id().clone()), "\n", gm);
            crate::core::rt::trace::TraceM::add_message_context(m, r)
        } else {
            Ok(MessageData::of_goal(goal.mvar_id().clone()))
        }
    })
}

// C entry signatures (owned arguments where the compiled code passes them owned).

/// `Goal.ppENodeRef`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.ppENodeRef", boxed)]
pub fn entry_goal_pp_enode_ref(m: &mut MetaM<'_>, goal: &Goal, e: Expr) -> Res<MessageData> {
    goal_pp_enode_ref(m, goal, &e)
}

/// `Goal.ppState`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Goal.ppState", boxed)]
pub fn entry_goal_pp_state(m: &mut MetaM<'_>, goal: &Goal) -> Res<MessageData> {
    goal_pp_state(m, goal)
}

/// `ppGoals`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.ppGoals", boxed)]
pub fn entry_pp_goals(m: &mut MetaM<'_>, goals: &List<Goal>) -> Res<MessageData> {
    pp_goals(m, goals)
}

/// `ppExprArray`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.ppExprArray", boxed)]
pub fn entry_pp_expr_array(
    cls: Name,
    header: LString,
    es: LArray<Expr>,
    cls_elem: Name,
    collapsed: bool,
) -> MessageData {
    let es: Vec<Expr> = es.iter().cloned().collect();
    pp_expr_array(&cls, header.as_str(), &es, &cls_elem, collapsed)
}

/// `isSupportApp`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.isSupportApp", boxed)]
pub fn entry_is_support_app(m: &mut MetaM<'_>, e: Expr) -> Res<bool> {
    is_support_app(m, &e)
}

/// `ppEqc`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.ppEqc")]
pub fn entry_pp_eqc(eqc: List<Expr>, children: LArray<MessageData>) -> MessageData {
    let eqc: Vec<Expr> = eqc.iter().cloned().collect();
    pp_eqc(&eqc, children.iter().cloned().collect())
}

/// `Arith.Cutsat.pp?`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.Arith.Cutsat.pp?", boxed)]
pub fn entry_cutsat_pp_q(m: &mut MetaM<'_>, goal: &Goal) -> Res<LOption<MessageData>> {
    cutsat_pp_q(m, goal)
}

/// `goalDiagToMessageData`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.goalDiagToMessageData", boxed)]
pub fn entry_goal_diag_to_message_data(
    m: &mut MetaM<'_>,
    goal: Goal,
    config: &Config,
    rings: &Rings,
    num_branches: &Nat,
    header: LString,
    collapsed_main: bool,
) -> Res<MessageData> {
    let goal = &goal;
    goal_diag_to_message_data(
        m,
        goal,
        config,
        rings,
        num_branches,
        header.as_str(),
        collapsed_main,
    )
}

/// `goalToMessageData`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.goalToMessageData", boxed)]
pub fn entry_goal_to_message_data(
    m: &mut MetaM<'_>,
    goal: Goal,
    config: Config,
    rings: Rings,
    num_branches: Nat,
) -> Res<MessageData> {
    goal_to_message_data(m, &goal, &config, &rings, &num_branches)
}

/// `isGadget declName` (private, `PP.lean`).
#[lean_obj::lean_export("_private.Lean.Meta.Tactic.Grind.PP.0.Lean.Meta.Grind.isGadget", boxed)]
pub fn is_gadget(decl_name: &lean_types::init::prelude::Name) -> bool {
    decl_name == NESTED_DECIDABLE.get() || decl_name == LEFT_INV.get()
}

/// `isBuiltin declName` (private, `PP.lean`).
#[lean_obj::lean_export(
    "_private.Lean.Meta.Tactic.Grind.PP.0.Lean.Meta.Grind.isBuiltin",
    boxed
)]
pub fn is_builtin(decl_name: &lean_types::init::prelude::Name) -> bool {
    decl_name == ITE.get() || decl_name == DITE.get() || decl_name == CAST.get()
}

/// `pushMsg m` (private): the report's next message.
fn push_msg(out: &mut Vec<MessageData>, msg: MessageData) {
    out.push(msg);
}

/// `ppCutsat` (private): cutsat's assignment, when complete.
fn pp_cutsat(m: &mut MetaM<'_>, goal: &Goal, out: &mut Vec<MessageData>) -> Res<()> {
    if let Some(msg) = cutsat_pp_q(m, goal)?.get() {
        push_msg(out, msg.clone());
    }
    Ok(())
}

/// `ppLinarith` (private): linarith's report.
fn pp_linarith(m: &mut MetaM<'_>, goal: &Goal, out: &mut Vec<MessageData>) -> Res<()> {
    if let Some(msg) = crate::grind::arith::linear::pp::pp_q(m, goal)? {
        push_msg(out, msg);
    }
    Ok(())
}

/// `ppCommRing rings` (private): the rings' report.
fn pp_comm_ring(
    m: &mut MetaM<'_>,
    goal: &Goal,
    rings: &Rings,
    out: &mut Vec<MessageData>,
) -> Res<()> {
    if let Some(msg) = crate::grind::arith::comm_ring::pp::pp_q(m, goal, rings)?.get() {
        push_msg(out, msg.clone());
    }
    Ok(())
}

/// `ppAC` (private): the AC solver's report.
fn pp_ac(m: &mut MetaM<'_>, goal: &Goal, out: &mut Vec<MessageData>) -> Res<()> {
    if let Some(msg) = crate::grind::ac::pp::pp_q(m, goal)? {
        push_msg(out, msg);
    }
    Ok(())
}
