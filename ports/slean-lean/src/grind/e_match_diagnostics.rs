//! Port of Lean v4.37.0's `src/Lean/Meta/Tactic/Grind/EMatchDiagnostics.lean`: the E-matching
//! diagnostics (`mkEMatchDiagMessages`): the theorem instance counts, the instantiation graph's
//! high-cost and excessively branching instances.
//!
//! The graph's `Std.HashMap EMatchDiagNode NodeInfo` is a Lean hash map of node indices (keys
//! hashed and compared by the derived `Hashable` / `BEq` instances), so its traversal order is
//! Lean's; `List.mergeSort` and `Array.qsort` are replayed exactly.
//!
//! Safe code over the `MetaM` handle and lean-types views; entries from export!.

use crate::grind::handles::Res;
use crate::m;
use lean_obj::{Nat, Obj, Value};
use lean_types::Option as LOption;
use lean_types::init::prelude::Name;
use lean_types::lean::local_context::LocalContext;
use lean_types::lean::message::MessageData;
use lean_types::lean::meta::tactic::grind::theorems::OriginView;
use lean_types::lean::meta::tactic::grind::types::{
    Counters, CountersApi, EMatchDiagInfo, EMatchDiagInfoApi, EMatchDiagNode, EMatchDiagNodeApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;
use slean_rt::containers::key::KeyOps;

crate::name! {
    CLS_THM = "thm",
    CLS_EMATCH = "ematch",
}

pub(crate) struct NodeOps;

impl KeyOps for NodeOps {
    // The derived instances (lean-types').
    fn hash(&self, k: &Obj) -> u64 {
        lean_types::derive::Hashable::hash(EMatchDiagNode::cast_ref(k))
    }
    fn eq(&self, a: &Obj, b: &Obj) -> bool {
        lean_types::derive::BEq::beq(EMatchDiagNode::cast_ref(a), EMatchDiagNode::cast_ref(b))
    }
}

/// A graph node's `NodeInfo`: its children (a Lean `Std.HashSet EMatchDiagNode`) and context.
struct NodeInfo {
    children: Obj,
    lctx: LocalContext,
}

/// `InstGraph`: the Lean map from nodes to indices into `infos`.
struct Graph {
    map: Obj,
    infos: Vec<NodeInfo>,
}

impl Graph {
    fn index(&self, n: &EMatchDiagNode) -> Option<usize> {
        slean_rt::containers::hash_map::raw::find_entry(&NodeOps, &self.map, n.obj())
            .and_then(|(_, v)| Nat::cast_ref(v).to_small())
    }

    /// `InstGraph.registerNode graph info`: `info.insert target { children := {}, lctx }`.
    fn register_node(&mut self, info: &EMatchDiagInfo) {
        let empty = slean_rt::containers::hash_map::raw::empty(8);
        match self.index(info.target()) {
            Some(i) => {
                self.infos[i] = NodeInfo {
                    children: empty,
                    lctx: info.lctx().clone(),
                }
            }
            None => {
                let i = self.infos.len();
                self.infos.push(NodeInfo {
                    children: empty,
                    lctx: info.lctx().clone(),
                });
                let map = std::mem::replace(&mut self.map, Obj::boxed(0));
                self.map = slean_rt::containers::hash_map::raw::insert(
                    &NodeOps,
                    map,
                    info.target().obj().clone(),
                    Nat::small(i).into_obj(),
                    true,
                );
            }
        }
    }

    /// `InstGraph.ofTrace trace`.
    fn of_trace(trace: &[EMatchDiagInfo]) -> Graph {
        let mut g = Graph {
            map: slean_rt::containers::hash_map::raw::empty(8),
            infos: Vec::new(),
        };
        for info in trace {
            g.register_node(info);
        }
        for entry in trace {
            for source in entry.sources().iter() {
                // `addEdge source target`: `children.insert target` (if new) when `source` is a node.
                if let Some(i) = g.index(source) {
                    let set = std::mem::replace(&mut g.infos[i].children, Obj::boxed(0));
                    g.infos[i].children = slean_rt::containers::hash_map::raw::insert(
                        &NodeOps,
                        set,
                        entry.target().obj().clone(),
                        Obj::boxed(0),
                        false,
                    );
                }
            }
        }
        g
    }

    /// `info.toList`: the reverse of the map's traversal order.
    fn to_list(&self) -> Vec<(EMatchDiagNode, usize)> {
        let mut v =
            slean_rt::containers::hash_map::raw::fold(&self.map, Vec::new(), |mut acc, k, x| {
                acc.push((
                    EMatchDiagNode::cast_ref(k).clone(),
                    Nat::cast_ref(x).to_small().unwrap_or(0),
                ));
                acc
            });
        v.reverse();
        v
    }

    /// `info.keysArray`: the map's traversal order.
    fn keys(&self) -> Vec<usize> {
        slean_rt::containers::hash_map::raw::fold(&self.map, Vec::new(), |mut acc, _, x| {
            acc.push(Nat::cast_ref(x).to_small().unwrap_or(0));
            acc
        })
    }

    fn children(&self, i: usize) -> Vec<EMatchDiagNode> {
        slean_rt::containers::hash_map::raw::fold(
            &self.infos[i].children,
            Vec::new(),
            |mut acc, k, _| {
                acc.push(EMatchDiagNode::cast_ref(k).clone());
                acc
            },
        )
    }

    fn children_size(&self, i: usize) -> usize {
        slean_rt::containers::hash_map::raw::size(&self.infos[i].children)
    }
}

/// `List.mergeSort xs le` (`Init/Data/List/Sort/Basic.lean`): split in two (the first half
/// rounded up), sort each, merge taking from the left when `le`.
fn merge_sort<T: Clone>(xs: Vec<T>, le: &impl Fn(&T, &T) -> bool) -> Vec<T> {
    if xs.len() < 2 {
        return xs;
    }
    let n = xs.len().div_ceil(2);
    let mut l = xs;
    let r = l.split_off(n);
    let (l, r) = (merge_sort(l, le), merge_sort(r, le));
    let mut out = Vec::with_capacity(l.len() + r.len());
    let (mut i, mut j) = (0, 0);
    while i < l.len() && j < r.len() {
        if le(&l[i], &r[j]) {
            out.push(l[i].clone());
            i += 1;
        } else {
            out.push(r[j].clone());
            j += 1;
        }
    }
    out.extend_from_slice(&l[i..]);
    out.extend_from_slice(&r[j..]);
    out
}

/// `formatCost cost`: one decimal (`(cost * 10).round.toUInt64`).
pub fn format_cost(cost: f64) -> String {
    let tenths = (cost * 10.0).round() as u64;
    format!("{}.{}", tenths / 10, tenths % 10)
}

fn opt_nat(m: &mut MetaM<'_>, o: &lean_types::lean::data::options::Option<Nat>) -> usize {
    let (name, default) = crate::core::rt::imports::nat_option(o);
    let opts = m.inner().ctx().to_cold().options();
    crate::core::rt::options::get_nat(&opts, &name, default)
}

/// `addMessageContext msg` under `withLCtx' lctx`.
fn in_lctx(
    m: &mut MetaM<'_>,
    lctx: &LocalContext,
    k: impl FnOnce(&mut MetaM<'_>) -> Res<MessageData>,
) -> Res<MessageData> {
    use crate::core::rt::trace::TraceM;
    use lean_types::lean::meta::basic::ContextApi;
    let ctx = m.ctx().clone().with_lctx(lctx.clone());
    let mut m2 = m.rebind(&ctx);
    let msg = k(&mut m2)?;
    m2.add_message_context(msg)
}

fn infer(m: &mut MetaM<'_>, e: &lean_types::lean::expr::Expr) -> Res<lean_types::lean::expr::Expr> {
    crate::grind::meta_calls::infer_type(m, e.clone())
}

/// `mkCostMessages diag`: the instances whose cost (one plus their share of the cost of the
/// instances they led to) reaches `costThreshold`, and every node's cost.
fn mk_cost_messages(
    m: &mut MetaM<'_>,
    g: &Graph,
    diag: &[EMatchDiagInfo],
) -> Res<(Option<MessageData>, Vec<f64>)> {
    let mut costs = vec![0.0f64; g.infos.len()];
    for i in g.keys() {
        costs[i] = 1.0;
    }
    for v in diag.iter().rev() {
        let cost_v = g.index(v.target()).map(|i| costs[i]).unwrap_or(0.0);
        let sources: Vec<&EMatchDiagNode> = v.sources().iter().collect();
        let num_parents = sources.len() as f64;
        for parent in sources {
            if let Some(p) = g.index(parent) {
                costs[p] += cost_v / num_parents;
            }
        }
    }
    let limit = opt_nat(
        m,
        crate::lean_globals::lean::meta::tactic::grind::types::COST_THRESHOLD.get(),
    ) as f64;
    let nodes: Vec<(EMatchDiagNode, usize)> = g
        .to_list()
        .into_iter()
        .filter(|(_, i)| costs[*i] >= limit)
        .collect();
    let nodes = merge_sort(
        nodes,
        &|l: &(EMatchDiagNode, usize), r: &(EMatchDiagNode, usize)| costs[r.1] <= costs[l.1],
    );
    if nodes.is_empty() {
        return Ok((None, costs));
    }
    let mut msgs = Vec::new();
    for (node, i) in nodes {
        let cost = format_cost(costs[i]);
        let msg = in_lctx(m, &g.infos[i].lctx.clone(), |m| {
            let ty = infer(m, node.proof())?;
            let body = m!(
                crate::grind::theorems::pp(node.origin().clone()),
                " : ",
                ty,
                " ↦ ",
                cost
            );
            Ok(crate::grind::main_result::trace_node(
                CLS_THM.get(),
                body,
                Vec::new(),
            ))
        })?;
        msgs.push(msg);
    }
    Ok((
        Some(crate::grind::main_result::trace_node(
            CLS_THM.get(),
            m!("High Cost Instances"),
            msgs,
        )),
        costs,
    ))
}

/// `mkBranchingMessages cost`: the instances with at least `branchThreshold` direct follow-ups.
fn mk_branching_messages(m: &mut MetaM<'_>, g: &Graph, costs: &[f64]) -> Res<Option<MessageData>> {
    let limit = opt_nat(
        m,
        crate::lean_globals::lean::meta::tactic::grind::types::BRANCH_THRESHOLD.get(),
    );
    let nodes: Vec<(EMatchDiagNode, usize)> = g
        .to_list()
        .into_iter()
        .filter(|(_, i)| g.children_size(*i) >= limit)
        .collect();
    // `Prod.lexLt (rhs.children.size, cost[rhs]) (lhs.children.size, cost[lhs])`.
    let nodes = merge_sort(
        nodes,
        &|l: &(EMatchDiagNode, usize), r: &(EMatchDiagNode, usize)| {
            let (a1, b1) = (g.children_size(r.1), costs[r.1]);
            let (a2, b2) = (g.children_size(l.1), costs[l.1]);
            a1 < a2 || (a1 == a2 && b1 < b2)
        },
    );
    if nodes.is_empty() {
        return Ok(None);
    }
    let mut msgs = Vec::new();
    for (node, i) in nodes {
        let count = g.children_size(i);
        let lctx = g.infos[i].lctx.clone();
        let msg = in_lctx(m, &lctx, |m| {
            let mut children = Vec::new();
            for c in g.children(i) {
                let clctx = match g.index(&c) {
                    Some(ci) => g.infos[ci].lctx.clone(),
                    None => crate::grind::handles::panic_m(
                        "PANIC at Std.HashMap.get! Std.Data.HashMap.Basic: key is not present in hash table",
                    )?,
                };
                let cm = in_lctx(m, &clctx, |m| {
                    let ty = infer(m, c.proof())?;
                    let body = m!(crate::grind::theorems::pp(c.origin().clone()), ": ", ty);
                    Ok(crate::grind::main_result::trace_node(
                        CLS_THM.get(),
                        body,
                        Vec::new(),
                    ))
                })?;
                children.push(cm);
            }
            let ty = infer(m, node.proof())?;
            let body = m!(
                crate::grind::theorems::pp(node.origin().clone()),
                ": ",
                ty,
                " has ",
                count.to_string(),
                " direct follow up instances"
            );
            Ok(crate::grind::main_result::trace_node(
                CLS_THM.get(),
                body,
                children,
            ))
        })?;
        msgs.push(msg);
    }
    Ok(Some(crate::grind::main_result::trace_node(
        CLS_THM.get(),
        m!("Excessively Branching Instances"),
        msgs,
    )))
}

/// `counterMsgs counters`: the theorem instance counts, by count then name.
fn counter_msgs(counters: &Counters) -> MessageData {
    use lean_types::lean::data::persistent_hash_map::PersistentHashMap;
    use lean_types::lean::expr::FVarId;
    use slean_rt::containers::phash_map::PersistentHashMapExt;
    let names = PersistentHashMap::<FVarId, Name>::cast_ref(counters.fvar_user_names());
    let data: Vec<(bool, Name, Nat)> =
        slean_rt::containers::phash_map::raw::foldl(counters.thm(), Vec::new(), |mut acc, k, v| {
            let origin = lean_types::lean::meta::tactic::grind::theorems::Origin::cast_ref(k);
            let c = Nat::cast_ref(v).clone();
            match origin.view() {
                OriginView::Fvar { fvar_id } => {
                    let n = names.find(fvar_id).cloned().unwrap_or_else(Name::anonymous);
                    acc.push((false, n, c));
                }
                OriginView::Decl { decl_name } => acc.push((true, decl_name.clone(), c)),
                OriginView::Local { id } => acc.push((false, id.clone(), c)),
                OriginView::Stx { id, .. } => acc.push((false, id.clone(), c)),
            }
            acc
        });
    counters_with_origin_to_message_data("Theorem Instance Count", CLS_THM.get(), data)
}

/// `countersWithOriginToMessageData header cls data`: the counts by count (descending) then name,
/// a declaration's name as a constant (`.decl` origins, the flag).
fn counters_with_origin_to_message_data(
    header: &str,
    cls: &Name,
    mut data: Vec<(bool, Name, Nat)>,
) -> MessageData {
    crate::grind::main_result::lean_qsort(
        &mut data,
        &|a: &(bool, Name, Nat), b: &(bool, Name, Nat)| {
            if a.2 == b.2 {
                crate::data::data::name::lt(&a.1, &b.1)
            } else {
                a.2 > b.2
            }
        },
    );
    let msgs: Vec<MessageData> = data
        .into_iter()
        .map(|(is_decl, name, c)| {
            let body = if is_decl {
                m!(
                    crate::data::vocab::message_format::of_const_name_port(name, false),
                    " ↦ ",
                    c.to_string()
                )
            } else {
                m!(
                    crate::data::vocab::message::message_of_name(name),
                    " ↦ ",
                    c.to_string()
                )
            };
            crate::grind::main_result::trace_node(cls, body, Vec::new())
        })
        .collect();
    crate::grind::main_result::trace_node(cls, crate::core::rt::message::of_str(header), msgs)
}

/// `mkEMatchDiagMessages trace counters`.
pub fn mk_ematch_diag_messages(
    m: &mut MetaM<'_>,
    trace: &lean_types::lean::data::persistent_array::PersistentArray<EMatchDiagInfo>,
    counters: &Counters,
) -> Res<Option<MessageData>> {
    use slean_rt::containers::PersistentArrayExt;
    let mut msgs = Vec::new();
    if slean_rt::containers::phash_map::raw::foldl(counters.thm(), false, |_, _, _| true) {
        msgs.push(counter_msgs(counters));
    }
    let entries: Vec<EMatchDiagInfo> = trace.foldl(Vec::new(), |mut v, e| {
        v.push(e.clone());
        v
    });
    if !entries.is_empty() {
        let g = Graph::of_trace(&entries);
        let (msg, costs) = mk_cost_messages(m, &g, &entries)?;
        if let Some(msg) = msg {
            msgs.push(msg);
        }
        if let Some(msg) = mk_branching_messages(m, &g, &costs)? {
            msgs.push(msg);
        }
    }
    if msgs.is_empty() {
        return Ok(None);
    }
    Ok(Some(crate::grind::main_result::trace_node(
        CLS_EMATCH.get(),
        m!("E-matching Diagnostics"),
        msgs,
    )))
}

/// `mkEMatchDiagMessages`'s C entry signature.
#[lean_obj::lean_export("Lean.Meta.Grind.mkEMatchDiagMessages", boxed)]
pub fn entry_mk_ematch_diag_messages(
    m: &mut MetaM<'_>,
    trace: &Obj,
    counters: &Counters,
) -> Res<LOption<MessageData>> {
    let trace =
        lean_types::lean::data::persistent_array::PersistentArray::<EMatchDiagInfo>::cast_ref(
            trace,
        );
    Ok(LOption::from_option(mk_ematch_diag_messages(
        m, trace, counters,
    )?))
}

/// `instInhabitedFloat` boxed: the constant `mkBranchingMessages`' `get!` panic specialization
/// returns (its `_boxed_const_1`).
#[lean_obj::lean_export(
    "panic._at_.Std.DHashMap.Internal.AssocList.get!._at_.Std.DHashMap.Internal.Raw₀.Const.get!._at_._private.Lean.Meta.Tactic.Grind.EMatchDiagnostics.0.Lean.Meta.Grind.mkBranchingMessages.spec_0.spec_0.spec_4._boxed_const_1",
    module = "Lean.Meta.Tactic.Grind.EMatchDiagnostics"
)]
pub fn branching_messages_panic_default() -> lean_obj::Obj {
    use lean_obj::ffi::IntoBoxed as _;
    0.0f64.into_boxed()
}
