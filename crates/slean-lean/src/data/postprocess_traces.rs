//! Port of Lean v4.36.0's `src/Lean/PostprocessTraces/Basic.lean` (Copyright 2026 Lean FRO, LLC,
//! Apache 2.0): trace trees (the structured view of a trace message that trace postprocessors
//! transform), their decomposition and reassembly, the tree operations, and the container of a
//! reported trace message with its postprocessing.

use crate::data::names::name as name_of;
use lean_obj::closure::Closure;
use lean_obj::{LArray, Obj, Value};
use lean_types::init::prelude::{Name, NameApi as _};
use lean_types::lean::exception::Exception;
use lean_types::lean::message::{
    BaseMessage, BaseMessageApi as _, MessageData, MessageDataApi as _, MessageDataView, TraceData,
    TraceDataApi as _, TraceResult,
};
use lean_types::lean::postprocess_traces::basic::{TraceTree, TraceTreeApi as _, TraceTreeView};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type CoreResult<T> = Result<T, Exception>;
type Message = BaseMessage<MessageData>;

/// `TraceTree.data?`: the node's `TraceData`, `none` for a leaf.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.data?", boxed)]
pub fn data_q(t: &TraceTree) -> lean_types::Option<TraceData> {
    match t.view() {
        TraceTreeView::Node { data, .. } => lean_types::Option::some(data.clone()),
        TraceTreeView::Leaf { .. } => lean_types::Option::none(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.children`: a node's children, `#[]` for a leaf.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.children", boxed)]
pub fn children(t: &TraceTree) -> LArray<TraceTree> {
    match t.view() {
        TraceTreeView::Node { children, .. } => children.clone(),
        TraceTreeView::Leaf { .. } => LArray::new(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.withChildren t children`: a node with its children replaced; a leaf unchanged.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.withChildren")]
pub fn with_children(t: TraceTree, children: LArray<TraceTree>) -> TraceTree {
    match t.view() {
        TraceTreeView::Node {
            data, msg, wrap, ..
        } => TraceTree::node(data.clone(), msg.clone(), children, wrap.clone()),
        TraceTreeView::Leaf { .. } => t,
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.modifyData t f`: a node with `f` applied to its `TraceData`; a leaf unchanged.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.modifyData")]
pub fn modify_data(t: TraceTree, f: Obj) -> TraceTree {
    match t.view() {
        TraceTreeView::Node {
            data,
            msg,
            children,
            wrap,
        } => {
            let data = Closure::cast_ref(&f).apply1(data.clone().into_obj());
            TraceTree::node(
                TraceData::from_obj(data),
                msg.clone(),
                children.clone(),
                wrap.clone(),
            )
        }
        TraceTreeView::Leaf { .. } => t,
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.elapsed`: the node's `stopTime - startTime` in seconds, `0` without data.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.elapsed", boxed)]
pub fn elapsed(t: &TraceTree) -> f64 {
    match t.view() {
        TraceTreeView::Node { data, .. } => data.stop_time() - data.start_time(),
        TraceTreeView::Leaf { .. } => 0.0,
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.selfElapsed`: `max 0 (t.elapsed - t.children.foldl (· + ·.elapsed) 0)`
/// (`max` of `maxOfLe`: `if 0 ≤ x then x else 0`).
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.selfElapsed", boxed)]
pub fn self_elapsed(t: &TraceTree) -> f64 {
    let kids = children(t).iter().fold(0.0, |s, c| s + elapsed(c));
    let x = elapsed(t) - kids;
    if 0.0 <= x { x } else { 0.0 }
}

/// `fun m => wrap (k m)`: a context wrapper `k` (`MessageData.withContext ctx` or
/// `.withNamingContext ctx`, by `naming`) inside `wrap` (`None` for `id`).
fn wrap_in(wrap: Option<Obj>, naming: bool, ctx: Obj) -> Obj {
    let caps = match wrap {
        Some(w) => vec![ctx, w],
        None => vec![ctx],
    };
    Closure::from_fn_with(caps, 1, move |caps, args| {
        let m = MessageData::from_obj(args.into_iter().next().expect("one argument"));
        let inner = if naming {
            MessageData::with_naming_context(Value::from_obj(caps[0].clone()), m)
        } else {
            MessageData::with_context(Value::from_obj(caps[0].clone()), m)
        };
        match caps.get(1) {
            Some(w) => Closure::cast_ref(w).apply1(inner.into_obj()),
            None => inner.into_obj(),
        }
    })
    .into_obj()
}

/// `wrap m`, `wrap` `None` for `id`.
fn apply_wrap(wrap: &Option<Obj>, m: MessageData) -> MessageData {
    match wrap {
        Some(w) => MessageData::from_obj(Closure::cast_ref(w).apply1(m.into_obj())),
        None => m,
    }
}

/// The identity closure (`id`), a node's `wrap` when no context wrapper was peeled off.
fn id_closure() -> Obj {
    Closure::from_fn_with(Vec::new(), 1, |_, args| {
        args.into_iter().next().expect("one argument")
    })
    .into_obj()
}

/// `TraceTree.ofMessageData msg`: trace message data decomposed into a tree, the context
/// wrappers peeled off above each node kept as its `wrap`.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.ofMessageData")]
pub fn of_message_data(msg: MessageData) -> TraceTree {
    of_message_data_go(None, msg)
}

/// `TraceTree.ofMessageData.go wrap`.
fn of_message_data_go(wrap: Option<Obj>, m: MessageData) -> TraceTree {
    match m.view() {
        MessageDataView::WithContext { a0, a1 } => of_message_data_go(
            Some(wrap_in(wrap, false, a0.clone().into_obj())),
            a1.clone(),
        ),
        MessageDataView::WithNamingContext { a0, a1 } => {
            of_message_data_go(Some(wrap_in(wrap, true, a0.clone().into_obj())), a1.clone())
        }
        MessageDataView::Trace {
            data,
            msg,
            children,
        } => {
            let kids: Vec<TraceTree> = children
                .iter()
                .map(|c| of_message_data_go(None, c.clone()))
                .collect();
            TraceTree::node(
                data.clone(),
                msg.clone(),
                LArray::from_vec(kids),
                wrap.unwrap_or_else(id_closure),
            )
        }
        _ => TraceTree::leaf(apply_wrap(&wrap, m)),
    }
}

/// `TraceTree.toMessageData`: a node's `wrap` around `.trace data msg` of its reassembled
/// children; a leaf's message.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.toMessageData")]
pub fn to_message_data(t: TraceTree) -> MessageData {
    to_message_data_ref(&t)
}

fn to_message_data_ref(t: &TraceTree) -> MessageData {
    match t.view() {
        TraceTreeView::Node {
            data,
            msg,
            children,
            wrap,
        } => {
            let kids: Vec<MessageData> = children.iter().map(to_message_data_ref).collect();
            let node = MessageData::trace(data.clone(), msg.clone(), LArray::from_vec(kids));
            MessageData::from_obj(Closure::cast_ref(wrap).apply1(node.into_obj()))
        }
        TraceTreeView::Leaf { msg } => msg.clone(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `p t` for a `TracePattern` (`TraceTree → CoreM Bool`).
fn pattern(m: &mut CoreM<'_>, p: &Obj, t: &TraceTree) -> CoreResult<bool> {
    let r = Closure::cast_ref(p)
        .call(m, vec![t.clone().into_obj()])
        .map_err(Exception::from_obj)?;
    Ok(r.unbox() == Some(1))
}

/// `TraceTree.collectSubtrees p t acc`: `acc` with `t` pushed when `p t`, else with the
/// maximal matching subtrees of its children, in order.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.collectSubtrees", boxed)]
pub fn collect_subtrees(
    m: &mut CoreM<'_>,
    p: Obj,
    t: TraceTree,
    acc: LArray<TraceTree>,
) -> CoreResult<LArray<TraceTree>> {
    if pattern(m, &p, &t)? {
        return Ok(acc.push(t));
    }
    let mut acc = acc;
    for c in children(&t).iter() {
        acc = collect_subtrees(m, p.clone(), c.clone(), acc)?;
    }
    Ok(acc)
}

/// `TraceTree.filterSubtrees p t`: `t` when `p t`; else `t` over its children's filtered
/// subtrees, `none` when none is left.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.filterSubtrees", boxed)]
pub fn filter_subtrees(
    m: &mut CoreM<'_>,
    p: Obj,
    t: TraceTree,
) -> CoreResult<lean_types::Option<TraceTree>> {
    if pattern(m, &p, &t)? {
        return Ok(lean_types::Option::some(t));
    }
    let mut kept = Vec::new();
    for c in children(&t).iter() {
        if let Some(c) = filter_subtrees(m, p.clone(), c.clone())?.get() {
            kept.push(c.clone());
        }
    }
    if kept.is_empty() {
        return Ok(lean_types::Option::none());
    }
    Ok(lean_types::Option::some(with_children(
        t,
        LArray::from_vec(kept),
    )))
}

/// `traceContainer? data`: the container `addTraceAsMessages` makes (``.tagged `trace <| .trace
/// _ _ roots``, maybe inside context wrappers) as the function rebuilding it from new roots and
/// its roots; `none` for any other message data.
#[lean_obj::lean_export("Lean.Elab.PostprocessTraces.traceContainer?")]
pub fn trace_container_q(
    data: MessageData,
) -> lean_types::Option<lean_types::Prod<Obj, LArray<MessageData>>> {
    trace_container_go(None, data)
}

/// `traceContainer?.go wrap`.
fn trace_container_go(
    wrap: Option<Obj>,
    m: MessageData,
) -> lean_types::Option<lean_types::Prod<Obj, LArray<MessageData>>> {
    match m.view() {
        MessageDataView::WithContext { a0, a1 } => trace_container_go(
            Some(wrap_in(wrap, false, a0.clone().into_obj())),
            a1.clone(),
        ),
        MessageDataView::WithNamingContext { a0, a1 } => {
            trace_container_go(Some(wrap_in(wrap, true, a0.clone().into_obj())), a1.clone())
        }
        MessageDataView::Tagged { a0, a1 } => {
            let MessageDataView::Trace {
                data,
                msg: head,
                children,
            } = a1.view()
            else {
                return lean_types::Option::none();
            };
            if !lean_types::derive::BEq::beq(
                a0,
                &Name::str(Name::anonymous(), lean_obj::LString::new("trace")),
            ) {
                return lean_types::Option::none();
            }
            // `fun children => wrap (.tagged n (.trace data head children))`.
            let mut caps = vec![
                a0.clone().into_obj(),
                data.clone().into_obj(),
                head.clone().into_obj(),
            ];
            caps.extend(wrap);
            let rebuild = Closure::from_fn_with(caps, 1, |caps, args| {
                let kids = args.into_iter().next().expect("one argument");
                let node = MessageData::trace(
                    Value::from_obj(caps[1].clone()),
                    Value::from_obj(caps[2].clone()),
                    Value::from_obj(kids),
                );
                let tagged = MessageData::tagged(Value::from_obj(caps[0].clone()), node);
                match caps.get(3) {
                    Some(w) => Closure::cast_ref(w).apply1(tagged.into_obj()),
                    None => tagged.into_obj(),
                }
            });
            lean_types::Option::some(lean_types::Prod::new(rebuild.into_obj(), children.clone()))
        }
        _ => lean_types::Option::none(),
    }
}

/// `postprocessMessage post msg`: a trace message's roots through `post` (a
/// `TracePostprocessor`), `none` when it drops them all; any other message unchanged.
#[lean_obj::lean_export("Lean.Elab.PostprocessTraces.postprocessMessage", boxed)]
pub fn postprocess_message(
    m: &mut CoreM<'_>,
    post: Obj,
    msg: Message,
) -> CoreResult<lean_types::Option<Message>> {
    let Some(c) = trace_container_q(msg.data().clone()).get().cloned() else {
        return Ok(lean_types::Option::some(msg));
    };
    let rebuild = c.fst().clone();
    let roots: Vec<TraceTree> = c.snd().iter().map(|r| of_message_data(r.clone())).collect();
    let roots = Closure::cast_ref(&post)
        .call(m, vec![LArray::from_vec(roots).into_obj()])
        .map_err(Exception::from_obj)?;
    let roots = <LArray<TraceTree> as Value>::cast_ref(&roots);
    if roots.is_empty() {
        return Ok(lean_types::Option::none());
    }
    let msgs: Vec<MessageData> = roots.iter().map(to_message_data_ref).collect();
    let data = Closure::cast_ref(&rebuild).apply1(LArray::from_vec(msgs).into_obj());
    Ok(lean_types::Option::some(
        msg.with_data(MessageData::from_obj(data)),
    ))
}

/// `TraceTree.cls?`: a node's trace class, `none` for a leaf.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.cls?", boxed)]
pub fn cls_q(t: &TraceTree) -> lean_types::Option<Name> {
    match t.view() {
        TraceTreeView::Node { data, .. } => lean_types::Option::some(data.cls().clone()),
        TraceTreeView::Leaf { .. } => lean_types::Option::none(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.result?`: a node's `TraceResult`, `none` for a leaf or a node without one.
pub fn result_q(t: &TraceTree) -> Option<TraceResult> {
    match t.view() {
        TraceTreeView::Node { data, .. } => data
            .result_q()
            .get()
            .map(|r| <lean_types::Boxed<TraceResult> as lean_types::BoxedApi<TraceResult>>::get(r)),
        TraceTreeView::Leaf { .. } => None,
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.result?` as Lean's `Option TraceResult`.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.result?", boxed)]
pub fn result_q_obj(t: &TraceTree) -> lean_types::Option<lean_types::Boxed<TraceResult>> {
    match result_q(t) {
        Some(r) => {
            lean_types::Option::some(<lean_types::Boxed<TraceResult> as lean_types::BoxedApi<
                TraceResult,
            >>::new(r))
        }
        None => lean_types::Option::none(),
    }
}

/// `TraceResult.toEmoji` (Lean/Message.lean).
fn to_emoji(r: TraceResult) -> &'static str {
    match r {
        TraceResult::Success => "✅️",
        TraceResult::Failure => "❌️",
        TraceResult::Error => "💥️",
    }
}

/// `TraceTree.headText`: the node's message (its `wrap` around it, without its children) as a
/// string, after its result's emoji; a leaf's message as a string.
#[lean_obj::lean_export("Lean.PostprocessTraces.TraceTree.headText", world, boxed)]
pub fn head_text(t: TraceTree) -> lean_obj::LString {
    match t.view() {
        TraceTreeView::Node { msg, wrap, .. } => {
            let m = MessageData::from_obj(Closure::cast_ref(wrap).apply1(msg.clone().into_obj()));
            let s = crate::data::vocab::message_format::message_to_string(m);
            match result_q(&t) {
                Some(r) => lean_obj::LString::new(&format!("{} {}", to_emoji(r), s.as_str())),
                None => s,
            }
        }
        TraceTreeView::Leaf { msg } => {
            crate::data::vocab::message_format::message_to_string(msg.clone())
        }
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

// Lean/PostprocessTraces/Postprocessors.lean: the built-in trace patterns and postprocessors.

/// `ofClass cls t`: whether the node's class is `cls`.
#[lean_obj::lean_export("Lean.PostprocessTraces.ofClass", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn of_class(_m: &mut CoreM<'_>, cls: Name, t: &TraceTree) -> CoreResult<bool> {
    Ok(cls_q(&t)
        .get()
        .is_some_and(|c| lean_types::derive::BEq::beq(c, &cls)))
}

/// `containsString pat t`: whether the node's class (`toString`) or head text contains `pat`.
#[lean_obj::lean_export(
    "Lean.PostprocessTraces.containsString",
    boxed,
    red_arg(x0, x1, void),
    red_arg_boxed
)]
pub fn contains_string(
    _m: &mut CoreM<'_>,
    pat: lean_obj::LString,
    t: TraceTree,
) -> CoreResult<bool> {
    if let Some(c) = cls_q(&t).get() {
        let s = slean_init::core_data::init::data::to_string::name::name_to_string(c.clone(), true);
        if s.as_str().contains(pat.as_str()) {
            return Ok(true);
        }
    }
    Ok(head_text(t).as_str().contains(pat.as_str()))
}

/// `succeeded t`: `t.result? == some .success`.
#[lean_obj::lean_export("Lean.PostprocessTraces.succeeded", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn succeeded(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Success))
}

/// `failed t`: `t.result? == some .failure`.
#[lean_obj::lean_export("Lean.PostprocessTraces.failed", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn failed(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Failure))
}

/// `errored t`: `t.result? == some .error`.
#[lean_obj::lean_export("Lean.PostprocessTraces.errored", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn errored(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Error))
}

/// `unsuccessful t`: a failure or an error.
#[lean_obj::lean_export("Lean.PostprocessTraces.unsuccessful", boxed, red_arg(x0 borrowed, void), red_arg_boxed)]
pub fn unsuccessful(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(matches!(
        result_q(&t),
        Some(TraceResult::Failure | TraceResult::Error)
    ))
}

/// `minTimeMs ms t`: `t.elapsed * 1000 ≥ ms`.
#[lean_obj::lean_export("Lean.PostprocessTraces.minTimeMs", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn min_time_ms(_m: &mut CoreM<'_>, ms: f64, t: &TraceTree) -> CoreResult<bool> {
    Ok(ms <= elapsed(&t) * 1000.0)
}

/// `minSelfTimeMs ms t`: `t.selfElapsed * 1000 ≥ ms`.
#[lean_obj::lean_export("Lean.PostprocessTraces.minSelfTimeMs", boxed, red_arg(x0, x1 borrowed, void), red_arg_boxed)]
pub fn min_self_time_ms(_m: &mut CoreM<'_>, ms: f64, t: &TraceTree) -> CoreResult<bool> {
    Ok(ms <= self_elapsed(&t) * 1000.0)
}

/// `filterSubtrees p roots`: `roots.filterMapM (·.filterSubtrees p)`.
#[lean_obj::lean_export("Lean.PostprocessTraces.filterSubtrees", boxed)]
pub fn filter_roots(
    m: &mut CoreM<'_>,
    p: Obj,
    roots: &LArray<TraceTree>,
) -> CoreResult<LArray<TraceTree>> {
    let mut out = Vec::new();
    for r in roots.iter() {
        if let Some(t) = filter_subtrees(m, p.clone(), r.clone())?.get() {
            out.push(t.clone());
        }
    }
    Ok(LArray::from_vec(out))
}

/// `hoist p roots`: the matching subtrees of every root, in order (`collectSubtrees`).
#[lean_obj::lean_export("Lean.PostprocessTraces.hoist", boxed)]
pub fn hoist(
    m: &mut CoreM<'_>,
    p: Obj,
    roots: &LArray<TraceTree>,
) -> CoreResult<LArray<TraceTree>> {
    let mut acc = LArray::new();
    for r in roots.iter() {
        acc = collect_subtrees(m, p.clone(), r.clone(), acc)?;
    }
    Ok(acc)
}

/// `exposeSubtrees.go p t`: the tree with every ancestor of a match uncollapsed, and whether it
/// holds one.
fn expose_go(m: &mut CoreM<'_>, p: &Obj, t: TraceTree) -> CoreResult<(TraceTree, bool)> {
    if pattern(m, p, &t)? {
        return Ok((t, true));
    }
    let mut kids = Vec::new();
    let mut below = false;
    for c in children(&t).iter() {
        let (c, b) = expose_go(m, p, c.clone())?;
        below |= b;
        kids.push(c);
    }
    let t = with_children(t, LArray::from_vec(kids));
    let t = if below {
        match t.view() {
            TraceTreeView::Node {
                data,
                msg,
                children,
                wrap,
            } => TraceTree::node(
                data.clone().with_collapsed(false),
                msg.clone(),
                children.clone(),
                wrap.clone(),
            ),
            _ => t,
        }
    } else {
        t
    };
    Ok((t, below))
}

/// `exposeSubtrees p roots`: each root with the ancestors of its matches expanded.
#[lean_obj::lean_export("Lean.PostprocessTraces.exposeSubtrees", boxed)]
pub fn expose_subtrees(
    m: &mut CoreM<'_>,
    p: Obj,
    roots: LArray<TraceTree>,
) -> CoreResult<LArray<TraceTree>> {
    let mut out = Vec::new();
    for r in roots.iter() {
        out.push(expose_go(m, &p, r.clone())?.0);
    }
    Ok(LArray::from_vec(out))
}

/// `m!"{msg}{suffix}"`'s parts: `msg` followed by the string pieces (each `stringToMessageData`).
fn append_text(msg: MessageData, parts: &[&str]) -> MessageData {
    parts.iter().fold(msg, |acc, p| {
        MessageData::compose(
            acc,
            crate::data::vocab::message_format::string_to_message_data_port(
                lean_obj::LString::new(p),
            ),
        )
    })
}

/// `countNodes.go t`: the tree with each node's head annotated with its subtree's node count.
fn count_go(t: &TraceTree) -> (TraceTree, u64) {
    match t.view() {
        TraceTreeView::Leaf { .. } => (t.clone(), 1),
        TraceTreeView::Node {
            data,
            msg,
            children,
            wrap,
        } => {
            let results: Vec<(TraceTree, u64)> = children.iter().map(count_go).collect();
            let n = results.iter().fold(1u64, |n, (_, k)| n + k);
            let suffix = if n == 1 { "" } else { "s" };
            // m!"{msg} ({n} node{suffix})"
            let msg = append_text(msg.clone(), &[" (", &n.to_string(), " node", suffix, ")"]);
            let kids = results.into_iter().map(|(c, _)| c).collect();
            (
                TraceTree::node(data.clone(), msg, LArray::from_vec(kids), wrap.clone()),
                n,
            )
        }
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `countNodes roots`: every subtree's node count appended to its head message.
#[lean_obj::lean_export(
    "Lean.PostprocessTraces.countNodes",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn count_nodes(_m: &mut CoreM<'_>, roots: LArray<TraceTree>) -> CoreResult<LArray<TraceTree>> {
    Ok(LArray::from_vec(
        roots.iter().map(|r| count_go(r).0).collect(),
    ))
}

/// `formatMs ms`: the tenths of `ms` rounded (`Float.round`, then `toUInt64`), as `12.3ms`.
fn format_ms(ms: f64) -> String {
    let r = (ms * 10.0).round();
    // `Float.toUInt64`: saturating, `NaN` and negatives `0`
    let tenths = if r.is_nan() || r <= 0.0 {
        0
    } else if r >= 18446744073709551615.0 {
        u64::MAX
    } else {
        r as u64
    };
    format!("{}.{}ms", tenths / 10, tenths % 10)
}

/// `selfTime.go t`: each timed node's head annotated with its self time.
fn self_time_go(t: &TraceTree) -> TraceTree {
    match t.view() {
        TraceTreeView::Leaf { .. } => t.clone(),
        TraceTreeView::Node {
            data,
            msg,
            children,
            wrap,
        } => {
            let msg = if data.start_time() == 0.0 {
                msg.clone()
            } else {
                // m!"{msg} (self: {formatMs (t.selfElapsed * 1000)})"
                let ms = format_ms(self_elapsed(t) * 1000.0);
                append_text(msg.clone(), &[" (self: ", &ms, ")"])
            };
            let kids = children.iter().map(self_time_go).collect();
            TraceTree::node(data.clone(), msg, LArray::from_vec(kids), wrap.clone())
        }
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `selfTime roots`: every timed subtree's self time appended to its head message.
#[lean_obj::lean_export(
    "Lean.PostprocessTraces.selfTime",
    boxed,
    red_arg(x0, void),
    red_arg_boxed
)]
pub fn self_time(_m: &mut CoreM<'_>, roots: LArray<TraceTree>) -> CoreResult<LArray<TraceTree>> {
    Ok(LArray::from_vec(roots.iter().map(self_time_go).collect()))
}
// The command-level part: Lean/PostprocessTraces/Basic.lean's `Lean.Elab.PostprocessTraces`
// helpers and Lean/PostprocessTraces/PostprocessTracesCommand.lean's elaborator.

use lean_types::init::prelude::{Preresolved, SourceInfo, Syntax, SyntaxView};
use lean_types::lean::elab::command::{
    ContextApi as CommandContextApi, State as CommandState, StateApi as CommandStateApi,
};
use lean_types::lean::expr::Expr;
use lean_types::monad::{CommandM, TermM};

lean_obj::import! {
    /// `addMacroScope mainModule n scp`.
    fn add_macro_scope(main_module: Name, n: Name, scp: lean_obj::Nat) -> Name = "l_Lean_addMacroScope";
    /// `Expr.hasSyntheticSorry e`.
    fn expr_has_synthetic_sorry(e: &Expr) -> bool = "l_Lean_Expr_hasSyntheticSorry";
}

/// `` `(open Lean.PostprocessTraces in ($post : TracePostprocessor)) `` as `evalPostprocessor`'s
/// quotation builds it: at `SourceInfo.fromRef ref`, each identifier with the current macro
/// scope and the declarations and open namespaces its site preresolves.
fn postprocessor_syntax(m: &mut TermM<'_>, post: Syntax) -> Syntax {
    let core = m.inner().inner().ctx();
    let info: SourceInfo =
        slean_init::core_data::init::prelude::source_info_from_ref(core.r#ref(), false);
    let quot = core.to_cold().quot_context().clone();
    let scope = core.to_cold().curr_macro_scope().clone();
    let atom = |s: &str| Syntax::atom(info.clone(), lean_obj::LString::new(s));
    let ident = |raw: &str, val: Name, pre: Vec<Preresolved>| {
        Syntax::ident(
            info.clone(),
            slean_init::core_data::init::prelude::string_to_raw_substring_prime(
                lean_obj::LString::new(raw),
            ),
            add_macro_scope(quot.clone(), val, scope.clone()),
            lean_types::List::from_vec(pre),
        )
    };
    let node =
        |kind: Name, args: Vec<Syntax>| Syntax::node(info.clone(), kind, LArray::from_vec(args));
    let null = name_of(&["null"]);
    let pt = name_of(&["Lean", "PostprocessTraces"]);
    let open_ns = ident(
        "Lean.PostprocessTraces",
        pt.clone(),
        vec![Preresolved::namespace(pt.clone())],
    );
    let open_simple = node(
        name_of(&["Lean", "Parser", "Command", "openSimple"]),
        vec![node(null.clone(), vec![open_ns])],
    );
    // the hygiene info carries the namespaces open at the quotation
    let hygiene = ident(
        "",
        Name::anonymous(),
        vec![
            Preresolved::namespace(name_of(&["Lean", "Elab", "PostprocessTraces"])),
            Preresolved::namespace(name_of(&["Lean", "Elab", "Command"])),
            Preresolved::namespace(pt.clone()),
        ],
    );
    let lparen = node(
        name_of(&["Lean", "Parser", "Term", "hygienicLParen"]),
        vec![atom("("), node(name_of(&["hygieneInfo"]), vec![hygiene])],
    );
    let ty = ident(
        "TracePostprocessor",
        name_of(&["TracePostprocessor"]),
        vec![Preresolved::decl(
            name_of(&["Lean", "PostprocessTraces", "TracePostprocessor"]),
            lean_types::List::nil(),
        )],
    );
    let ascription = node(
        name_of(&["Lean", "Parser", "Term", "typeAscription"]),
        vec![lparen, post, atom(":"), node(null, vec![ty]), atom(")")],
    );
    node(
        name_of(&["Lean", "Parser", "Term", "open"]),
        vec![atom("open"), open_simple, atom("in"), ascription],
    )
}

/// `Exception.internal id`.
fn internal_exception(
    id: lean_types::lean::internal_exception_id::InternalExceptionId,
) -> Exception {
    use lean_types::lean::exception::ExceptionApi as _;
    Exception::internal(
        id,
        crate::lean_globals::lean::data::kv_map::EMPTY.get().clone(),
    )
}

/// `Exception.internal abortTermExceptionId`: what `throwAbortTerm` throws.
fn abort_term() -> Exception {
    internal_exception(
        crate::lean_globals::lean::elab::exception::ABORT_TERM_EXCEPTION_ID
            .get()
            .clone(),
    )
}

/// `evalPostprocessor post` (private): the postprocessor term, opened in `Lean.PostprocessTraces`
/// and ascribed `TracePostprocessor`, elaborated without modifying the environment and evaluated;
/// elaboration errors abort (`throwAbortTerm`) instead of a redundant `sorryAx` evaluation error.
#[lean_obj::lean_export(
    "_private.Lean.PostprocessTraces.Basic.0.Lean.Elab.PostprocessTraces.evalPostprocessor",
    boxed
)]
pub fn eval_postprocessor(
    m: &mut TermM<'_>,
    post: lean_types::init::prelude::TSyntax,
) -> CoreResult<Obj> {
    let post = Syntax::from_obj(post.into_obj());
    use lean_types::lean::core_m::StateApi as _;
    let stx = postprocessor_syntax(m, post);
    let ty: Expr = crate::data::vocab::expr::mk_const(
        name_of(&["Lean", "PostprocessTraces", "TracePostprocessor"]),
        lean_types::List::nil(),
    );
    // `withoutModifyingEnv`: `withEnv (← getEnv).unlockAsync`, TermElabM's `setEnv` (MetaM's
    // `modifyEnv`) before and after.
    let saved = m.inner().inner().with_state(|s| s.env().clone());
    let unlocked = crate::env::environment::unlock_async(saved.clone());
    meta_set_env(m, unlocked);
    let r = (|| -> CoreResult<Obj> {
        let e = crate::elab::term::term_elab_m::elab_term_ensuring_type(
            m,
            stx,
            lean_types::Option::some(ty.clone()),
            true,
            true,
            lean_types::Option::none(),
        )?;
        crate::elab::synthetic_m_vars::synthesize_synthetic_mvars_no_postponing(m, false)?;
        // `instantiateMVars e`
        let e = if crate::data::vocab::expr::has_mvar(&e) {
            use lean_types::lean::meta::basic::StateApi as _;
            let mctx = m.inner().with_state(|s| s.mctx().clone());
            let r =
                crate::data::vocab::metavar_context::instantiate::instantiate_mvars_core(mctx, e);
            let (e, mctx) = (r.fst().clone(), r.snd().clone());
            m.inner_mut().state().update(|s| s.with_mctx(mctx));
            e
        } else {
            e
        };
        if expr_has_synthetic_sorry(&e) {
            return Err(abort_term());
        }
        let mvars = crate::meta::collect_mvars::exports::get_mvars(m.inner_mut(), e.clone())?;
        if crate::elab::term::term_elab_m::log_unassigned_using_error_infos(
            m,
            &mvars,
            lean_types::Option::none(),
        )? {
            return Err(abort_term());
        }
        // the cast is sound: `e` was elaborated at `TracePostprocessor`
        crate::meta::eval::exports::eval_expr(
            m.inner_mut(),
            ty,
            e,
            lean_types::lean::declaration::DefinitionSafety::from_repr(1),
            true,
        )
    })();
    meta_set_env(m, saved);
    r
}

/// `setEnv env` in TermElabM: MetaM's `modifyEnv fun _ => env`, which resets the core and meta
/// caches too.
fn meta_set_env(m: &mut TermM<'_>, env: lean_types::lean::environment::LeanEnvironment) {
    use lean_types::lean::core_m::StateApi as _;
    use lean_types::lean::meta::basic::StateApi as _;
    let core_cache = crate::lean_globals::lean::core_m::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.inner_mut()
        .inner_mut()
        .state()
        .update(|s| s.with_env(env).with_cache(core_cache));
    let meta_cache = crate::lean_globals::lean::meta::basic::INST_INHABITED_CACHE_DEFAULT
        .get()
        .clone();
    m.inner_mut().state().update(|s| s.with_cache(meta_cache));
}

/// `evalPostprocessorTopLevel post`: the postprocessor evaluated by `runTermElabM`, the trace
/// state restored afterwards so that the term's own elaboration leaves no traces.
#[lean_obj::lean_export("Lean.Elab.PostprocessTraces.evalPostprocessorTopLevel", boxed)]
pub fn eval_postprocessor_top_level(
    m: &mut CommandM<'_>,
    post: lean_types::init::prelude::TSyntax,
) -> CoreResult<Obj> {
    let saved = m.with_state(|s| s.trace_state().clone());
    let f = Closure::from_monadic_fn_with::<lean_types::monad::TermFamily>(
        vec![post.into_obj()],
        1,
        |m, caps, _| {
            eval_postprocessor(
                m,
                lean_types::init::prelude::TSyntax::from_obj(caps[0].clone()),
            )
            .map_err(Value::into_obj)
        },
    );
    let r = crate::elab::command::run_term_elab_m(m, f.into_obj());
    m.state().update(|s| s.with_trace_state(saved));
    r
}

/// `runAndCollectMessages cmd`: every message the command produces, synchronous ones and its
/// snapshot tasks' (which are then cleared, so nothing is reported twice); the message log and
/// the info trees recorded before are restored around it, even on an exception.
#[lean_obj::lean_export("Lean.Elab.PostprocessTraces.runAndCollectMessages", boxed)]
pub fn run_and_collect_messages(m: &mut CommandM<'_>, cmd: Syntax) -> CoreResult<LArray<Message>> {
    use lean_types::lean::elab::info_tree::types::InfoStateApi as _;
    use lean_types::lean::language::basic::{
        DiagnosticsApi as _, SnapshotApi as _, SnapshotTaskApi as _,
    };
    let empty = || crate::lean_globals::lean::message::EMPTY.get().clone();
    let saved = m.with_state(|s| s.messages().clone());
    let saved_trees = m.with_state(|s| s.info_state().trees().clone());
    m.state().update(|s| s.with_messages(empty()));
    let r = (|| -> CoreResult<LArray<Message>> {
        // `withReader ({ · with snap? := none })`
        let ctx = m.ctx().clone().with_snap_q(lean_types::Option::none());
        m.with_ctx(&ctx, |m| {
            crate::elab::command::elab_command_top_level(m, cmd)
        })?;
        let tasks = m.with_state(|s| s.snapshot_tasks().clone());
        let mut from_tasks = empty();
        for t in tasks.iter() {
            let tree = t.task().get();
            let inner = crate::elab::language::basic::get_all(tree.clone())
                .iter()
                .fold(empty(), |acc, snap| {
                    crate::data::vocab::message::message_log_append(
                        acc,
                        snap.diagnostics().msg_log().clone(),
                    )
                });
            from_tasks = crate::data::vocab::message::message_log_append(from_tasks, inner);
        }
        let msgs = crate::data::vocab::message::message_log_append(
            m.with_state(|s| s.messages().clone()),
            from_tasks,
        );
        m.state()
            .update(|s| s.with_snapshot_tasks(LArray::new()).with_messages(empty()));
        Ok(crate::data::vocab::message::to_array(&msgs))
    })();
    // `finally`: the earlier trees and messages before the new ones
    m.state().update(|s: CommandState| {
        let trees = crate::data::data::persistent_array::append(
            saved_trees.clone(),
            s.info_state().trees(),
        );
        let info = s.info_state().clone().with_trees(trees);
        let msgs =
            crate::data::vocab::message::message_log_append(saved.clone(), s.messages().clone());
        s.with_info_state(info).with_messages(msgs)
    });
    r
}

/// `logException ex` in `CommandElabM`.
fn log_exception(m: &mut CommandM<'_>, ex: Exception) -> CoreResult<()> {
    crate::elab::command::log_exception_spec(m, ::lean_obj::retype(ex)).map(|_| ())
}

/// `elabPostprocessTraces` (`@[command_elab postprocessTracesCmd]`): `postprocess_traces post in
/// cmd` runs `cmd` and adds each message it produced through `post` (an error in `post` logged
/// and the identity used; a failure of `post` on a message logged and the message kept).
#[lean_obj::lean_export(
    "Lean.Elab.PostprocessTraces.elabPostprocessTraces",
    boxed,
    types(ret = "()")
)]
pub fn elab_postprocess_traces(m: &mut CommandM<'_>, stx: Syntax) -> CoreResult<Obj> {
    let kind = name_of(&["Lean", "PostprocessTraces", "postprocessTracesCmd"]);
    let (post, cmd) = match stx.view() {
        SyntaxView::Node { kind: k, args, .. }
            if lean_types::derive::BEq::beq(k, &kind) && args.len() == 4 =>
        {
            (args.get(1).cloned(), args.get(3).cloned())
        }
        _ => (None, None),
    };
    let (Some(post), Some(cmd)) = (post, cmd) else {
        return Err(internal_exception(
            crate::lean_globals::lean::elab::exception::UNSUPPORTED_SYNTAX_EXCEPTION_ID
                .get()
                .clone(),
        ));
    };
    let post = match eval_postprocessor_top_level(
        m,
        lean_types::init::prelude::TSyntax::from_obj(post.into_obj()),
    ) {
        Ok(p) => p,
        // CommandElabM's `catch` rethrows an interrupt.
        Err(ex) if crate::env::exception::is_interrupt(&ex) => return Err(ex),
        Err(ex) => {
            log_exception(m, ex)?;
            // `fun roots => return roots`
            Closure::from_monadic_fn::<lean_types::monad::CoreFamily>(1, |_, mut args| {
                Ok(args.remove(0))
            })
            .into_obj()
        }
    };
    for msg in run_and_collect_messages(m, cmd)?.iter() {
        let caps = vec![post.clone(), msg.clone().into_obj()];
        let x = Closure::from_monadic_fn_with::<lean_types::monad::CoreFamily>(
            caps,
            0,
            |m, caps, _| {
                postprocess_message(m, caps[0].clone(), Message::from_obj(caps[1].clone()))
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
            },
        );
        let add = |m: &mut CommandM<'_>, msg: Message| {
            m.state().update(|s: CommandState| {
                let log = crate::data::vocab::message::add(msg, s.messages().clone());
                s.with_messages(log)
            })
        };
        match crate::elab::command::lift_core_m(m, x.into_obj())
            .map(lean_obj::retype::<Obj, lean_types::Option<Message>>)
        {
            Ok(r) => {
                if let Some(msg) = r.get() {
                    add(m, msg.clone());
                }
            }
            Err(ex) if crate::env::exception::is_interrupt(&ex) => return Err(ex),
            Err(ex) => {
                log_exception(m, ex)?;
                add(m, msg.clone());
            }
        }
    }
    Ok(Obj::boxed(0))
}

/// `instance : Inhabited TracePostprocessor := ⟨fun roots => pure roots⟩`'s lambda (a `CoreM`
/// action): the roots unchanged.
#[lean_obj::lean_export(
    "Lean.PostprocessTraces.instInhabitedTracePostprocessor._lam_0",
    via = "Lean.Core.CoreM",
    boxed
)]
pub fn inst_inhabited_trace_postprocessor_lam_0(
    _m: &mut lean_types::monad::CoreM<'_>,
    roots: Obj,
) -> Result<Obj, lean_types::lean::exception::Exception> {
    Ok(roots)
}

lean_obj::import! {
    /// `throwError` at `CommandElabM` (Lean/Exception.lean through
    /// `instAddErrorMessageContextCommandElabM`, Lean/Elab/Command.lean): slean-elab's port, under
    /// the symbol of its `elabCommandUsing` specialization (the same function).
    pap fn command_throw_error_pap() -> Closure = "l_Lean_throwError___at___00__private_Lean_Elab_Command_0__Lean_Elab_Command_elabCommandUsing_spec__0___boxed" / 5;
}

/// `Lean.throwError` specialized at `elabStoreTraceAs` (StoredTraces.lean's `store_traces_as`
/// command, through `addConstInfo`'s unknown-constant error; `CommandElabM`): `throwError msg` in
/// `CommandElabM`, which [`command_throw_error_pap`] is.
#[lean_obj::lean_export("Lean.throwError._at_.Lean.throwErrorAt._at_.Lean.throwUnknownIdentifierAt._at_.Lean.throwUnknownConstantAt._at_.Lean.throwUnknownConstant._at_.Lean.getConstVal._at_.Lean.mkConstWithLevelParams._at_.Lean.Elab.addConstInfo._at_.Lean.Elab.PostprocessTraces.elabStoreTraceAs.spec_3.spec_5.spec_6.spec_9.spec_12.spec_14.spec_16.spec_18", erased = [0], world, boxed)]
pub fn throw_error_at_elab_store_trace_as(msg: Obj, ctx: &Obj, s: &Obj) -> Obj {
    command_throw_error_pap().apply(vec![
        Obj::boxed(0),
        msg,
        ctx.clone(),
        s.clone(),
        Obj::boxed(0),
    ])
}

/// Specializations plugins compiled by slean reuse from Lean's specialization cache, so slean
/// exports them whatever else references them (spec 016 FR62 keeps an internal export a Rust string
/// names): tests/misc_dir/plugin's `SnakeLinter` calls the first.
pub const PLUGIN_ABI: &[&str] = &[
    "l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstVal___at___00Lean_mkConstWithLevelParams___at___00Lean_Elab_addConstInfo___at___00Lean_Elab_PostprocessTraces_elabStoreTraceAs_spec__3_spec__5_spec__6_spec__9_spec__12_spec__14_spec__16_spec__18",
];

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, nat, obj, s};
    lean_obj::import! {
        fn f_l_lean_name_mkstr1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr1";
        fn f_l_lean_name_mkstr3(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_Name_mkStr3";
        pap fn p_l_lean_postprocesstraces_instinhabitedtracepostprocessor_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PostprocessTraces_instInhabitedTracePostprocessor___lam__0___boxed" / 4;
    }
    lean_obj::global! {
        pub static G_L_LEAN_MESSAGEDATA_NIL: lean_obj::Obj = "l_Lean_MessageData_nil";
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PostprocessTraces.instInhabitedTracePostprocessor", module = "Lean.PostprocessTraces.Basic")] pub c_l_lean_postprocesstraces_instinhabitedtracepostprocessor "Lean.PostprocessTraces.instInhabitedTracePostprocessor" = {
        obj(p_l_lean_postprocesstraces_instinhabitedtracepostprocessor_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PostprocessTraces.instInhabitedTraceTree", module = "Lean.PostprocessTraces.Basic")] pub c_l_lean_postprocesstraces_instinhabitedtracetree "Lean.PostprocessTraces.instInhabitedTraceTree" = {
        let v1555_x_1 = G_L_LEAN_MESSAGEDATA_NIL.get().clone();
        ctor(1, [v1555_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PostprocessTraces.postprocessTracesCmd", module = "Lean.PostprocessTraces.PostprocessTracesCommand")] pub c_l_lean_postprocesstraces_postprocesstracescmd "Lean.PostprocessTraces.postprocessTracesCmd" = {
        let v1584_x_1 = nat(0);
        let v1583_x_1 = s("command");
        let v1584_x_2 = f_l_lean_name_mkstr1(v1583_x_1.clone());
        let v1585_x_1 = ctor(7, [v1584_x_2.clone(), v1584_x_1.clone()], 0).finish();
        let v1578_x_1 = s("ppLine");
        let v1579_x_1 = f_l_lean_name_mkstr1(v1578_x_1.clone());
        let v1580_x_1 = ctor(0, [v1579_x_1.clone()], 0).finish();
        let v1575_x_1 = s(" in");
        let v1576_x_1 = ctor(5, [v1575_x_1.clone()], 0).finish();
        let v1572_x_1 = nat(0);
        let v1592_x_1 = s("term");
        let v1572_x_2 = f_l_lean_name_mkstr1(v1592_x_1.clone());
        let v1573_x_1 = ctor(7, [v1572_x_2.clone(), v1572_x_1.clone()], 0).finish();
        let v1590_x_1 = s("postprocess_traces ");
        let v1573_x_2 = ctor(5, [v1590_x_1.clone()], 0).finish();
        let v1573_x_3 = c_l_lean_postprocesstraces_postprocesstracescmd_closed_5();
        let v1576_x_2 = ctor(2, [v1573_x_3.clone(), v1573_x_2.clone(), v1573_x_1.clone()], 0).finish();
        let v1576_x_3 = c_l_lean_postprocesstraces_postprocesstracescmd_closed_5();
        let v1580_x_2 = ctor(2, [v1576_x_3.clone(), v1576_x_2.clone(), v1576_x_1.clone()], 0).finish();
        let v1580_x_3 = c_l_lean_postprocesstraces_postprocesstracescmd_closed_5();
        let v1585_x_2 = ctor(2, [v1580_x_3.clone(), v1580_x_2.clone(), v1580_x_1.clone()], 0).finish();
        let v1585_x_3 = c_l_lean_postprocesstraces_postprocesstracescmd_closed_5();
        let v1586_x_1 = ctor(2, [v1585_x_3.clone(), v1585_x_2.clone(), v1585_x_1.clone()], 0).finish();
        let v1586_x_2 = nat(1022);
        let v1587_x_1 = s("postprocessTracesCmd");
        let v1587_x_2 = s("PostprocessTraces");
        let v1587_x_3 = s("Lean");
        let v1586_x_3 = f_l_lean_name_mkstr3(v1587_x_3.clone(), v1587_x_2.clone(), v1587_x_1.clone());
        ctor(3, [v1586_x_3.clone(), v1586_x_2.clone(), v1586_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { pub(crate) c_l_lean_postprocesstraces_postprocesstracescmd_closed_5 "Lean.PostprocessTraces.postprocessTracesCmd._closed_5" = { let x_1 = s("andthen"); f_l_lean_name_mkstr1(x_1.clone()) } }
}
