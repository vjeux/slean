//! Port of Lean v4.36.0's `src/Lean/PostprocessTraces/Basic.lean` (Copyright 2026 Lean FRO, LLC,
//! Apache 2.0): trace trees (the structured view of a trace message that trace postprocessors
//! transform), their decomposition and reassembly, the tree operations, and the container of a
//! reported trace message with its postprocessing.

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
pub fn data_q(t: &TraceTree) -> lean_types::Option<TraceData> {
    match t.view() {
        TraceTreeView::Node { data, .. } => lean_types::Option::some(data.clone()),
        TraceTreeView::Leaf { .. } => lean_types::Option::none(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.children`: a node's children, `#[]` for a leaf.
pub fn children(t: &TraceTree) -> LArray<TraceTree> {
    match t.view() {
        TraceTreeView::Node { children, .. } => children.clone(),
        TraceTreeView::Leaf { .. } => LArray::new(),
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.withChildren t children`: a node with its children replaced; a leaf unchanged.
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
pub fn elapsed(t: &TraceTree) -> f64 {
    match t.view() {
        TraceTreeView::Node { data, .. } => data.stop_time() - data.start_time(),
        TraceTreeView::Leaf { .. } => 0.0,
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

/// `TraceTree.selfElapsed`: `max 0 (t.elapsed - t.children.foldl (· + ·.elapsed) 0)`
/// (`max` of `maxOfLe`: `if 0 ≤ x then x else 0`).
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
pub fn head_text(t: TraceTree) -> lean_obj::LString {
    match t.view() {
        TraceTreeView::Node { msg, wrap, .. } => {
            let m = MessageData::from_obj(Closure::cast_ref(wrap).apply1(msg.clone().into_obj()));
            let s = lean_calls::lean::message::message_data_to_string(m);
            match result_q(&t) {
                Some(r) => lean_obj::LString::new(&format!("{} {}", to_emoji(r), s.as_str())),
                None => s,
            }
        }
        TraceTreeView::Leaf { msg } => {
            lean_calls::lean::message::message_data_to_string(msg.clone())
        }
        TraceTreeView::_Phantom(n, _) => match n {},
    }
}

// Lean/PostprocessTraces/Postprocessors.lean: the built-in trace patterns and postprocessors.

/// `ofClass cls t`: whether the node's class is `cls`.
pub fn of_class(_m: &mut CoreM<'_>, cls: Name, t: &TraceTree) -> CoreResult<bool> {
    Ok(cls_q(&t)
        .get()
        .is_some_and(|c| lean_types::derive::BEq::beq(c, &cls)))
}

/// `containsString pat t`: whether the node's class (`toString`) or head text contains `pat`.
pub fn contains_string(
    _m: &mut CoreM<'_>,
    pat: lean_obj::LString,
    t: TraceTree,
) -> CoreResult<bool> {
    if let Some(c) = cls_q(&t).get() {
        let s = lean_calls::init::data::to_string::name::to_string(c.clone(), true);
        if s.as_str().contains(pat.as_str()) {
            return Ok(true);
        }
    }
    Ok(head_text(t).as_str().contains(pat.as_str()))
}

/// `succeeded t`: `t.result? == some .success`.
pub fn succeeded(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Success))
}

/// `failed t`: `t.result? == some .failure`.
pub fn failed(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Failure))
}

/// `errored t`: `t.result? == some .error`.
pub fn errored(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(result_q(&t) == Some(TraceResult::Error))
}

/// `unsuccessful t`: a failure or an error.
pub fn unsuccessful(_m: &mut CoreM<'_>, t: &TraceTree) -> CoreResult<bool> {
    Ok(matches!(
        result_q(&t),
        Some(TraceResult::Failure | TraceResult::Error)
    ))
}

/// `minTimeMs ms t`: `t.elapsed * 1000 ≥ ms`.
pub fn min_time_ms(_m: &mut CoreM<'_>, ms: f64, t: &TraceTree) -> CoreResult<bool> {
    Ok(ms <= elapsed(&t) * 1000.0)
}

/// `minSelfTimeMs ms t`: `t.selfElapsed * 1000 ≥ ms`.
pub fn min_self_time_ms(_m: &mut CoreM<'_>, ms: f64, t: &TraceTree) -> CoreResult<bool> {
    Ok(ms <= self_elapsed(&t) * 1000.0)
}

/// `filterSubtrees p roots`: `roots.filterMapM (·.filterSubtrees p)`.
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
            lean_calls::lean::message::string_to_message_data(lean_obj::LString::new(p)),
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
pub fn self_time(_m: &mut CoreM<'_>, roots: LArray<TraceTree>) -> CoreResult<LArray<TraceTree>> {
    Ok(LArray::from_vec(roots.iter().map(self_time_go).collect()))
}
