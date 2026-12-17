//! Port of `Lean/Server/FileWorker/WidgetRequests.lean` (string search and match highlighting).

use lean_obj::closure::Closure;
use lean_obj::{Int, LArray, LByteArray, LString, Nat, Obj, Value};
use lean_types::init::prelude::PosRaw;
use lean_types::lean::server::file_worker::widget_requests::TaggedTextHighlightState;
use lean_types::lean::widget::tagged_text::TaggedText;
use lean_types::prelude::*;
use lean_types::{Option as LOption, Prod};

fn pos(n: usize) -> PosRaw {
    PosRaw::mk(Nat::small(n))
}

fn idx(p: &PosRaw) -> usize {
    p.byte_idx().to_small().unwrap_or(usize::MAX)
}

/// `Lean.Widget.kmpSearch query text`: the byte positions of every match of `query` in `text`
/// (Knuth–Morris–Pratt over the UTF-8 bytes).
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.kmpSearch")]
pub fn kmp_search(query: LString, text: LString) -> LArray<PosRaw> {
    if query.as_bytes().is_empty() {
        return LArray::new();
    }
    let q = query.as_bytes();
    let t = text.as_bytes();
    let table = kmp_search_build_kmp_table_bytes(q);
    let mut r = Vec::new();
    let mut qi: i64 = 0;
    for (ti, &b) in t.iter().enumerate() {
        while qi >= 0 && b != q.get(qi as usize).copied().unwrap_or(0) {
            qi = table.get(qi as usize).copied().unwrap_or(0);
        }
        qi += 1;
        if qi as usize == q.len() {
            r.push(pos((ti + 1) - q.len()));
            qi = table.get(qi as usize).copied().unwrap_or(0);
        }
    }
    LArray::from_vec(r)
}

fn kmp_search_build_kmp_table_bytes(w: &[u8]) -> Vec<i64> {
    let mut t = Vec::with_capacity(w.len());
    let mut n: i64 = -1;
    t.push(n);
    for &wi in w {
        while n >= 0 && w.get(n as usize).copied().unwrap_or(0) != wi {
            n = t.get(n as usize).copied().unwrap_or(0);
        }
        n += 1;
        t.push(n);
    }
    t
}

/// `kmpSearch.buildKMPTable w`: the failure table of the pattern.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.kmpSearch.buildKMPTable",
    boxed
)]
pub fn kmp_search_build_kmp_table(w: &lean_types::ByteArray) -> LArray<Int> {
    let bytes = LByteArray::from_obj(w.clone().into_obj());
    LArray::from_vec(
        kmp_search_build_kmp_table_bytes(bytes.as_slice())
            .into_iter()
            .map(Int::from_i64)
            .collect(),
    )
}

/// `Lean.Widget.contains query text`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.contains",
    boxed
)]
pub fn widget_contains(query: LString, text: LString) -> bool {
    !kmp_search(query, text).is_empty()
}

/// `Lean.Widget.matchEndPos query startPos`: `startPos + query`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.matchEndPos",
    boxed
)]
pub fn match_end_pos(query: &LString, start_pos: &PosRaw) -> PosRaw {
    PosRaw::mk(
        start_pos
            .byte_idx()
            .clone()
            .add(&Nat::small(query.as_bytes().len())),
    )
}

/// `Lean.Widget.highlightStringMatches? query text matchPositions highlight offset mapIdx`: the
/// text with its matches tagged `highlight` (`none` without any).
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightStringMatches?", erased = [0], red_arg(x1, x2, x3, x4, x5, x6))]
pub fn highlight_string_matches_q(
    query: LString,
    text: LString,
    match_positions: LArray<PosRaw>,
    highlight: Obj,
    offset: PosRaw,
    map_idx: Obj,
) -> LOption<TaggedText<Obj>> {
    if query.as_bytes().is_empty() || text.as_bytes().is_empty() || match_positions.is_empty() {
        return LOption::none();
    }
    let map_idx = Closure::from_obj(map_idx);
    let end = text.as_bytes().len();
    let off = idx(&offset);
    let mut any_match = false;
    let mut r: Vec<TaggedText<Obj>> = Vec::new();
    let mut p = 0usize;
    for i in 0..match_positions.len() {
        if p >= end {
            break;
        }
        let i = Nat::from_obj(map_idx.clone().apply1(Nat::small(i).into_obj()))
            .to_small()
            .unwrap_or(usize::MAX);
        let global_match_pos = match match_positions.get(i) {
            Some(m) => m.clone(),
            None => array_get_panic(),
        };
        let match_pos = idx(&global_match_pos).saturating_sub(off);
        if match_pos >= end {
            break;
        }
        if let Some(non_match) =
            highlight_string_matches_q_non_match_q(&text, &pos(p), &pos(match_pos)).get()
        {
            r.push(non_match.clone());
        }
        let global_match_end_pos = match_end_pos(&query, &global_match_pos);
        let match_end = idx(&global_match_end_pos).saturating_sub(off);
        let m = slean_rt_std::string::utf8_extract(
            &text,
            ::lean_obj::retype_ref(&pos(match_pos)),
            ::lean_obj::retype_ref(&pos(match_end)),
        );
        r.push(TaggedText::tag(highlight.clone(), TaggedText::text(m)));
        p = match_end;
        any_match = true;
    }
    if let Some(non_match) = highlight_string_matches_q_non_match_q(&text, &pos(p), &pos(end)).get()
    {
        r.push(non_match.clone());
    }
    if !any_match {
        return LOption::none();
    }
    if r.len() == 1 {
        return LOption::some(r.pop().unwrap());
    }
    LOption::some(TaggedText::append(LArray::from_vec(r)))
}

/// `ms[i]!` out of bounds: the runtime`s `lean_array_get_panic`, then the default position.
fn array_get_panic() -> PosRaw {
    let msg = LString::new("Error: index out of bounds");
    lean_types::externs::init::prelude::panic_core::<PosRaw>(
        &lean_types::init::prelude::Inhabited::from_obj(pos(0).into_obj()),
        msg,
    )
}

/// `highlightStringMatches?.nonMatch? p matchPosition`: the text between, if any.
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightStringMatches?.nonMatch?", erased = [0], boxed, red_arg(x1 borrowed, x2 borrowed, x3 borrowed), red_arg_boxed)]
pub fn highlight_string_matches_q_non_match_q(
    text: &LString,
    p: &PosRaw,
    match_position: &PosRaw,
) -> LOption<TaggedText<Obj>> {
    if p.byte_idx() >= match_position.byte_idx() {
        return LOption::none();
    }
    let non_match = slean_rt_std::string::utf8_extract(
        text,
        ::lean_obj::retype_ref(p),
        ::lean_obj::retype_ref(match_position),
    );
    LOption::some(TaggedText::text(non_match))
}

/// `advanceTaggedTextHighlightState.updateMatches query ms p`: the matches ending after `p`
/// (the array holds them last-first).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.advanceTaggedTextHighlightState.updateMatches",
    boxed
)]
pub fn advance_tagged_text_highlight_state_update_matches(
    query: &LString,
    ms: LArray<PosRaw>,
    p: &PosRaw,
) -> LArray<PosRaw> {
    let n = ms.len();
    let mut v: Vec<PosRaw> = ms.iter().cloned().collect();
    for i in 0..n {
        let m = match ms.get(n - i - 1) {
            Some(m) => m.clone(),
            None => array_get_panic(),
        };
        if p.byte_idx() >= match_end_pos(query, &m).byte_idx() {
            v.pop();
        }
    }
    LArray::from_vec(v)
}

/// `advanceTaggedTextHighlightState.updateState text isHighlighted` (StateM): past `text`.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.advanceTaggedTextHighlightState.updateState",
    boxed
)]
pub fn advance_tagged_text_highlight_state_update_state(
    text: &LString,
    is_highlighted: bool,
    s: TaggedTextHighlightState,
) -> Obj {
    let p = PosRaw::mk(
        s.p()
            .byte_idx()
            .clone()
            .add(&Nat::small(text.as_bytes().len())),
    );
    let ms = advance_tagged_text_highlight_state_update_matches(s.query(), s.ms().clone(), &p);
    let any_highlight = s.any_highlight() || is_highlighted;
    let s = s.with_p(p).with_ms(ms).with_any_highlight(any_highlight);
    Prod::new(Obj::boxed(0), s).into_obj()
}

/// `Lean.Widget.advanceTaggedTextHighlightState text highlighted` (StateM): the text with the
/// matches in it highlighted.
#[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.advanceTaggedTextHighlightState", erased = [0], red_arg(x1, x2, x3))]
pub fn advance_tagged_text_highlight_state(
    text: LString,
    highlighted: Obj,
    s: TaggedTextHighlightState,
) -> Obj {
    let query = s.query().clone();
    let p = s.p().clone();
    let ms = s.ms().clone();
    let n = ms.len();
    let map_idx = crate::server::support::closure_fn(1, move |a| {
        let i = Nat::from_obj(crate::server::support::arg1(a));
        Nat::small(n).sub(&i).sub(&Nat::small(1)).into_obj()
    });
    let highlighted_q =
        highlight_string_matches_q(query, text.clone(), ms, highlighted, p, map_idx.into_obj());
    let r = Prod::<Obj, TaggedTextHighlightState>::from_obj(
        advance_tagged_text_highlight_state_update_state(&text, highlighted_q.get().is_some(), s),
    );
    let s = r.view().1.clone();
    let tt = highlighted_q
        .get()
        .cloned()
        .unwrap_or_else(|| TaggedText::text(text));
    Prod::new(tt, s).into_obj()
}

// ---------------------------------------------------------------------------------------------
// The rest of WidgetRequests.lean (meta-match's share): popups, lazy trace children and the
// highlighting of `highlightMatches`.

pub mod popups {
    //! `makePopup`, `lazyTraceChildrenToInteractive` and `highlightMatches`.
    use crate::server::server::file_worker::request_handling::handlers::*;

    /// `makePopup i`: the hover popup of a subexpression's elaboration info (type, explicit form,
    /// docstring), run now as a finished task.
    #[lean_obj::lean_export("Lean.Widget.makePopup", io, boxed)]
    pub fn make_popup(
        i: lean_types::lean::server::rpc::basic::WithRpcRef<InfoWithCtx>,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        use lean_types::lean::server::rpc::basic::WithRpcRefApi;
        // `let i := i.val`
        let i = Shared::new(i.val().clone());
        let body = crate::server::support::closure_fn(2, move |args| {
            let (rc, _w) = support::arg2(args);
            let _rc = RequestContext::from_obj(rc);
            let i = i.get().clone();
            est_out(make_popup_body(i).map_err(Value::into_obj))
        });
        requests::request_m_pure_task(body.into_obj(), rc)
    }

    /// The `IO` part of `makePopup` (lifted into `RequestM`).
    pub(crate) fn make_popup_body(i: InfoWithCtx) -> Result<Obj, RequestError> {
        use lean_types::lean::elab::info_tree::types::InfoView;
        use lean_types::lean::elab::info_tree::util::InfoWithCtxApi;
        let info = i.info().clone();
        let lctx = info_tree_util::lctx(&info);
        let info2 = Shared::new(info.clone());
        let act = crate::server::support::closure_monadic_fn::<lean_types::monad::MetaFamily>(
            0,
            move |m, _| {
                let info = info2.get().clone();
                let r = (|| -> Result<InfoPopup, Exception> {
                    let type_q = match info_tree_util::type_q(m, info.clone())?.get() {
                        Some(t) => LOption::some(interactive_code::pp_expr_tagged(
                            m,
                            t.clone(),
                            default_delab(),
                        )?),
                        None => LOption::none(),
                    };
                    let expr_explicit_q = match info.view() {
                        InfoView::OfTermInfo { i: ti } => {
                            LOption::some(pp_expr_for_popup(m, ti.expr().clone(), true)?)
                        }
                        InfoView::OfDelabTermInfo { i: dti } => {
                            let ti = dti.to_term_info();
                            LOption::some(pp_expr_for_popup(m, ti.expr().clone(), dti.explicit())?)
                        }
                        InfoView::OfFieldInfo { i: fi } => {
                            let s =
                                slean_init::core_data::init::data::to_string::name::name_to_string(
                                    fi.field_name().clone(),
                                    true,
                                );
                            LOption::some(TaggedText::text(s))
                        }
                        _ => LOption::none(),
                    };
                    let doc = info_tree_util::doc_string_q(m, info.clone())?;
                    Ok(InfoPopup::mk(type_q, expr_explicit_q, doc))
                })();
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        let r: InfoPopup =
            info_tree_main::context_info_run_meta_m(i.ctx().clone(), lctx, act.into_obj())
                .map(lean_obj::retype)
                .map_err(requests::request_error_of_io_error)?;
        Ok(r.into_obj())
    }

    /// `makePopup.maybeWithoutTopLevelHighlight explicit tt`.
    pub(crate) fn maybe_without_top_level_highlight(
        explicit: bool,
        tt: CodeWithInfos,
    ) -> CodeWithInfos {
        use lean_types::lean::widget::tagged_text::TaggedTextView;
        if explicit && let TaggedTextView::Tag { a1, .. } = tt.view() {
            return a1.clone();
        }
        tt
    }

    /// `makePopup.ppExprForPopup e explicit`.
    pub(crate) fn pp_expr_for_popup(
        m: &mut MetaM<'_>,
        e: Expr,
        explicit: bool,
    ) -> Result<CodeWithInfos, Exception> {
        if explicit
            && let lean_types::lean::expr::ExprView::Mvar { mvar_id } = e.view()
            && let Some(e2) = meta_get_expr_mvar_assignment_q(m, mvar_id)
        {
            return pp_expr_for_popup_aux(m, e2, false);
        }
        pp_expr_for_popup_aux(m, e, explicit)
    }

    /// `makePopup.ppExprForPopupAux e explicit`.
    pub(crate) fn pp_expr_for_popup_aux(
        m: &mut MetaM<'_>,
        e: Expr,
        explicit: bool,
    ) -> Result<CodeWithInfos, Exception> {
        let delab = crate::server::support::closure_monadic_fn::<lean_types::monad::DelabFamily>(
            0,
            move |m, _| {
                let r = if explicit {
                    with_options_at_curr_pos(
                        m,
                        &[
                            PP_TAG_APP_FNS.get(),
                            PP_EXPLICIT.get(),
                            PP_MVARS_ANONYMOUS.get(),
                        ],
                        crate::pp::delab_builtins::entries21::delab_app,
                    )
                } else {
                    with_options_at_curr_pos(m, &[PP_PROOFS.get(), PP_SORRY_SOURCE.get()], |m| {
                        crate::pp::delab_basic::entries4::delab(m)
                    })
                };
                r.map(Value::into_obj).map_err(Value::into_obj)
            },
        );
        let tt = interactive_code::pp_expr_tagged(m, e, delab.into_obj())?;
        Ok(maybe_without_top_level_highlight(explicit, tt))
    }

    /// Nested `withOptionAtCurrPos n true do …` over `names` (outermost first), around `k`.
    pub(crate) fn with_options_at_curr_pos(
        m: &mut lean_types::monad::DelabM<'_>,
        names: &[&Name],
        k: fn(&mut lean_types::monad::DelabM<'_>) -> Result<TSyntax, Exception>,
    ) -> Result<TSyntax, Exception> {
        let Some((first, rest)) = names.split_first() else {
            return k(m);
        };
        let rest: Vec<lean_obj::Shared<Name>> = rest
            .iter()
            .map(|n| lean_obj::Shared::new((*n).clone()))
            .collect();
        let inner = crate::server::support::closure_monadic_fn::<lean_types::monad::DelabFamily>(
            0,
            move |m, _| {
                let refs: Vec<&Name> = rest.iter().map(|n| n.get()).collect();
                with_options_at_curr_pos(m, &refs, k)
                    .map(Value::into_obj)
                    .map_err(Value::into_obj)
            },
        );
        ::lean_obj::retype_result(crate::pp::delab_basic::entries5::with_option_at_curr_pos(
            m,
            (*first).clone(),
            lean_types::lean::data::kv_map::DataValue::of_bool(true),
            inner.into_obj(),
        ))
    }

    /// `lazyTraceChildrenToInteractive children`: the interactive messages of a trace node's
    /// children, run now as a finished task.
    #[lean_obj::lean_export("Lean.Widget.lazyTraceChildrenToInteractive", io, boxed)]
    pub fn lazy_trace_children_to_interactive(
        children: lean_types::lean::server::rpc::basic::WithRpcRef<
            lean_types::lean::widget::interactive_diagnostic::LazyTraceChildren,
        >,
        rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        let children = children.into_obj();
        use lean_types::lean::server::rpc::basic::{WithRpcRef, WithRpcRefApi};
        use lean_types::lean::widget::interactive_diagnostic::{
            LazyTraceChildren, LazyTraceChildrenApi,
        };
        let children = Shared::new(children);
        let body = crate::server::support::closure_fn(2, move |_args| {
            let c: WithRpcRef<LazyTraceChildren> = Value::from_obj(children.get().clone());
            let v = c.val().clone();
            let indent = v.indent().clone();
            let r = (|| -> Result<Obj, RequestError> {
                let mut out = Vec::new();
                for child in v.children().iter() {
                    let child: WithRpcRef<lean_types::lean::message::MessageData> =
                        Value::from_obj(child.clone().into_obj());
                    let m = crate::server::widget::interactive_diagnostic::msg_to_interactive(
                        child.val().clone(),
                        true,
                        indent.clone(),
                    );
                    out.push(m.map_err(requests::request_error_of_io_error)?);
                }
                Ok(LArray::from_vec(out).into_obj())
            })();
            est_out(r.map_err(Value::into_obj))
        });
        requests::request_m_pure_task(body.into_obj(), rc)
    }

    pub(crate) use lean_types::lean::message::{
        MessageData, MessageDataContext, NamingContext, NamingContextApi,
    };
    // ---------------------------------------------------------------------------------------------
    // The highlighting of `highlightMatches` (meta-match's share of WidgetRequests.lean).

    pub(crate) use lean_types::lean::server::file_worker::widget_requests::{
        Highlighted, HighlightedApi, HighlightedMsgEmbed, HighlightedMsgEmbedApi,
        HighlightedSubexprInfo, HighlightedSubexprInfoApi, TaggedTextHighlightState,
        TaggedTextHighlightStateApi,
    };
    pub(crate) use lean_types::lean::widget::interactive_diagnostic::{
        LazyTraceChildren, LazyTraceChildrenApi, MsgEmbed as WMsgEmbed,
        MsgEmbedView as WMsgEmbedView, StrictOrLazy as WStrictOrLazy,
        StrictOrLazyApi as WStrictOrLazyApi, StrictOrLazyView as WStrictOrLazyView,
    };
    pub(crate) use lean_types::lean::widget::tagged_text::{
        TaggedTextApi as WTaggedTextApi, TaggedTextView as WTaggedTextView,
    };

    pub(crate) type TT<T> = lean_types::lean::widget::tagged_text::TaggedText<T>;
    pub(crate) type HlChildren = WStrictOrLazy<
        LArray<TT<HighlightedMsgEmbed>>,
        lean_types::lean::server::rpc::basic::WithRpcRef<LazyTraceChildren>,
    >;

    /// `TaggedText.map f tt`.
    pub(crate) fn tt_map<A: Value, B: Value>(tt: &TT<A>, f: &dyn Fn(&A) -> B) -> TT<B> {
        match tt.view() {
            WTaggedTextView::Text { a0 } => TT::text(a0.clone()),
            WTaggedTextView::Append { a0 } => {
                TT::append(LArray::from_vec(a0.iter().map(|t| tt_map(t, f)).collect()))
            }
            WTaggedTextView::Tag { a0, a1 } => TT::tag(f(a0), tt_map(a1, f)),
            _ => unreachable!(),
        }
    }

    /// `findTaggedTextMatches query tt toText`: the match positions in the text of `tt`, each tag
    /// read as `toText` of it.
    pub(crate) fn find_tagged_text_matches<A: Value>(
        query: &LString,
        tt: &TT<A>,
        to_text: &dyn Fn(&A) -> LString,
    ) -> LArray<PosRaw> {
        // `tt.rewrite fun t _ => .text (toText t)` (a `TaggedText Empty`)
        fn rewrite<A: Value>(tt: &TT<A>, to_text: &dyn Fn(&A) -> LString) -> TT<Obj> {
            match tt.view() {
                WTaggedTextView::Text { a0 } => TT::text(a0.clone()),
                WTaggedTextView::Append { a0 } => TT::append(LArray::from_vec(
                    a0.iter().map(|t| rewrite(t, to_text)).collect(),
                )),
                WTaggedTextView::Tag { a0, .. } => TT::text(to_text(a0)),
                _ => unreachable!(),
            }
        }
        let text = crate::server::widget::tagged_text::strip_tags(rewrite(tt, to_text));
        crate::server::server::file_worker::widget_requests::kmp_search(query.clone(), text)
    }

    /// `highlightTaggedText.go tt` in `StateM TaggedTextHighlightState`, over erased tags: `text`
    /// nodes go through `advanceTaggedTextHighlightState`, tags through `highlight_tag`.
    pub(crate) fn highlight_tagged_text_go(
        tt: &TT<Obj>,
        highlighted: &Obj,
        highlight_tag: &dyn Fn(&Obj, TaggedTextHighlightState) -> (Obj, TaggedTextHighlightState),
        s: TaggedTextHighlightState,
    ) -> (TT<Obj>, TaggedTextHighlightState) {
        match tt.view() {
            WTaggedTextView::Text { a0 } => {
                let r = crate::server::server::file_worker::widget_requests::advance_tagged_text_highlight_state(
                a0.clone(),
                highlighted.clone(),
                s,
            );
                let p = Prod::<TT<Obj>, TaggedTextHighlightState>::from_obj(r);
                (p.fst().clone(), p.snd().clone())
            }
            WTaggedTextView::Append { a0 } => {
                let mut s = s;
                let mut out = Vec::with_capacity(a0.len());
                for t in a0.iter() {
                    let (t2, s2) = highlight_tagged_text_go(t, highlighted, highlight_tag, s);
                    out.push(t2);
                    s = s2;
                }
                (TT::append(LArray::from_vec(out)), s)
            }
            WTaggedTextView::Tag { a0, a1 } => {
                let (t, s) = highlight_tag(a0, s);
                let (a, s) = highlight_tagged_text_go(a1, highlighted, highlight_tag, s);
                (TT::tag(t, a), s)
            }
            _ => unreachable!(),
        }
    }

    /// `highlightTaggedText query tt highlighted toText highlightTag`: the text with the query's
    /// matches highlighted, and whether any was.
    pub(crate) fn highlight_tagged_text(
        query: &LString,
        tt: &TT<Obj>,
        highlighted: &Obj,
        to_text: &dyn Fn(&Obj) -> LString,
        highlight_tag: &dyn Fn(&Obj, TaggedTextHighlightState) -> (Obj, TaggedTextHighlightState),
    ) -> (TT<Obj>, bool) {
        let ms = find_tagged_text_matches(query, tt, to_text);
        let mut rev: Vec<PosRaw> = ms.iter().cloned().collect();
        rev.reverse();
        let s0 = TaggedTextHighlightState::mk(
            query.clone(),
            LArray::from_vec(rev),
            PosRaw::mk(Nat::small(0)),
            false,
        );
        let (tt, s) = highlight_tagged_text_go(tt, highlighted, highlight_tag, s0);
        (tt, s.any_highlight())
    }

    /// `HighlightedCodeWithInfos.ofCodeWithInfos c`.
    pub(crate) fn highlighted_code_of_code(c: &CodeWithInfos) -> TT<HighlightedSubexprInfo> {
        tt_map(c, &|i| HighlightedSubexprInfo::subexpr(i.clone()))
    }

    /// The `highlightTag` of `highlightCodeWithInfos`: `fun i _ => pure (.subexpr i)`.
    pub(crate) fn subexpr_tag(
        i: &Obj,
        s: TaggedTextHighlightState,
    ) -> (Obj, TaggedTextHighlightState) {
        (
            HighlightedSubexprInfo::subexpr(Value::from_obj(i.clone())).into_obj(),
            s,
        )
    }

    /// `highlightCodeWithInfos query c`.
    pub(crate) fn highlight_code_with_infos(
        query: &LString,
        c: &CodeWithInfos,
    ) -> (TT<HighlightedSubexprInfo>, bool) {
        let (tt, b) = highlight_tagged_text(
            query,
            &Value::from_obj(c.clone().into_obj()),
            &HighlightedSubexprInfo::highlighted().into_obj(),
            &|_| LString::new(""),
            &subexpr_tag,
        );
        (Value::from_obj(tt.into_obj()), b)
    }

    /// The `highlightCodeWithInfos` export (Lean itself does not call it).
    #[lean_obj::lean_export(
        "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightCodeWithInfos"
    )]
    pub fn highlight_code_with_infos_entry(
        query: LString,
        c: CodeWithInfos,
    ) -> lean_types::Prod<TT<HighlightedSubexprInfo>, lean_types::Boxed<bool>> {
        let (tt, b) = highlight_code_with_infos(&query, &c);
        lean_types::Prod::new(tt, lean_types::Boxed::new(b))
    }

    /// `HighlightedMsgEmbed.traceChildrenOfMsgEmbed children`.
    pub(crate) fn trace_children_of_msg_embed(
        c: &WStrictOrLazy<
            LArray<TT<WMsgEmbed>>,
            lean_types::lean::server::rpc::basic::WithRpcRef<LazyTraceChildren>,
        >,
    ) -> HlChildren {
        match c.view() {
            WStrictOrLazyView::Strict { a0 } => WStrictOrLazy::strict(LArray::from_vec(
                a0.iter()
                    .map(|c| tt_map(c, &highlighted_msg_embed_of))
                    .collect(),
            )),
            WStrictOrLazyView::Lazy { a0 } => WStrictOrLazy::lazy(a0.clone()),
            _ => unreachable!(),
        }
    }

    /// `HighlightedMsgEmbed.ofMsgEmbed e`.
    pub(crate) fn highlighted_msg_embed_of(e: &WMsgEmbed) -> HighlightedMsgEmbed {
        match e.view() {
            WMsgEmbedView::Expr { a0 } => HighlightedMsgEmbed::expr(highlighted_code_of_code(a0)),
            WMsgEmbedView::Goal { a0 } => HighlightedMsgEmbed::goal(a0.clone()),
            WMsgEmbedView::Widget { wi, alt } => {
                HighlightedMsgEmbed::widget(wi.clone(), tt_map(alt, &highlighted_msg_embed_of))
            }
            WMsgEmbedView::Trace {
                indent,
                cls,
                msg,
                collapsed,
                children,
            } => {
                let msg = tt_map(msg, &highlighted_msg_embed_of);
                let children = trace_children_of_msg_embed(children);
                HighlightedMsgEmbed::trace(indent.clone(), cls.clone(), msg, collapsed, children)
            }
            _ => unreachable!(),
        }
    }

    /// `HighlightedInteractiveMessage.ofInteractiveMessage msg`.
    pub(crate) fn highlighted_of_interactive_message(
        msg: &TT<WMsgEmbed>,
    ) -> TT<HighlightedMsgEmbed> {
        tt_map(msg, &highlighted_msg_embed_of)
    }

    /// `highlightInteractiveMessageWithExprs.go e _`: expressions highlighted in the same state, the
    /// rest as they are.
    pub(crate) fn highlight_interactive_message_with_exprs_go(
        e: &Obj,
        s: TaggedTextHighlightState,
    ) -> (Obj, TaggedTextHighlightState) {
        match WMsgEmbed::cast_ref(e).view() {
            WMsgEmbedView::Expr { a0 } => {
                let (tt, s) = highlight_tagged_text_go(
                    &Value::from_obj(a0.clone().into_obj()),
                    &HighlightedSubexprInfo::highlighted().into_obj(),
                    &subexpr_tag,
                    s,
                );
                (
                    HighlightedMsgEmbed::expr(Value::from_obj(tt.into_obj())).into_obj(),
                    s,
                )
            }
            _ => (
                highlighted_msg_embed_of(WMsgEmbed::cast_ref(e)).into_obj(),
                s,
            ),
        }
    }

    /// `highlightInteractiveMessageWithExprs query msg`: matches highlighted in the message text and
    /// inside its expressions.
    pub(crate) fn highlight_interactive_message_with_exprs(
        query: &LString,
        msg: &TT<WMsgEmbed>,
    ) -> (TT<HighlightedMsgEmbed>, bool) {
        // `toText`: an expression's text, nothing for the other embeddings.
        let to_text = |e: &Obj| -> LString {
            match WMsgEmbed::cast_ref(e).view() {
                WMsgEmbedView::Expr { a0 } => crate::server::widget::tagged_text::strip_tags(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(a0.clone())),
                ),
                _ => LString::new(""),
            }
        };
        let (tt, b) = highlight_tagged_text(
            query,
            &Value::from_obj(msg.clone().into_obj()),
            &HighlightedMsgEmbed::highlighted().into_obj(),
            &to_text,
            &highlight_interactive_message_with_exprs_go,
        );
        (Value::from_obj(tt.into_obj()), b)
    }

    /// `unfoldMessageDataTracesContaining query indent msg nctx ctx?`: the trace nodes whose message
    /// contains the query, and their ancestors, uncollapsed.
    pub(crate) fn unfold_message_data_traces_containing(
        query: &LString,
        indent: &Nat,
        msg: &MessageData,
        nctx: &NamingContext,
        ctx: Option<&MessageDataContext>,
    ) -> (MessageData, bool) {
        use lean_types::lean::message::{MessageDataApi, MessageDataView, TraceDataApi};
        match msg.view() {
            MessageDataView::Trace {
                data,
                msg: trace_msg,
                children,
            } => {
                let unfolded: Vec<(MessageData, bool)> = children
                    .iter()
                    .map(|c| unfold_message_data_traces_containing(query, indent, c, nctx, ctx))
                    .collect();
                let any_unfolded = unfolded.iter().any(|u| u.1);
                let children = LArray::from_vec(unfolded.into_iter().map(|u| u.0).collect());
                if any_unfolded {
                    return (
                        MessageData::trace(
                            data.clone().with_collapsed(false),
                            trace_msg.clone(),
                            children,
                        ),
                        true,
                    );
                }
                let ctx_opt = match ctx {
                    Some(c) => LOption::some(c.clone()),
                    None => LOption::none(),
                };
                let fmt = crate::data::vocab::message_format::format_aux(
                    nctx.clone(),
                    ctx_opt,
                    trace_msg.clone(),
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    fmt,
                    &Nat::small(120),
                    indent.clone(),
                    Nat::small(0),
                );
                if crate::server::server::file_worker::widget_requests::widget_contains(
                    query.clone(),
                    s,
                ) {
                    return (
                        MessageData::trace(
                            data.clone().with_collapsed(false),
                            trace_msg.clone(),
                            children,
                        ),
                        true,
                    );
                }
                (
                    MessageData::trace(data.clone(), trace_msg.clone(), children),
                    false,
                )
            }
            MessageDataView::WithContext { a0, a1 } => {
                let (m, u) =
                    unfold_message_data_traces_containing(query, indent, a1, nctx, Some(a0));
                (MessageData::with_context(a0.clone(), m), u)
            }
            MessageDataView::WithNamingContext { a0, a1 } => {
                let (m, u) = unfold_message_data_traces_containing(query, indent, a1, a0, ctx);
                (MessageData::with_naming_context(a0.clone(), m), u)
            }
            MessageDataView::Tagged { a0, a1 } => {
                let (m, u) = unfold_message_data_traces_containing(query, indent, a1, nctx, ctx);
                (MessageData::tagged(a0.clone(), m), u)
            }
            _ => (msg.clone(), false),
        }
    }

    /// `highlightMatchesAux query msg`: the message with the query's matches highlighted and the
    /// traces leading to them expanded.
    pub(crate) fn highlight_matches_aux(
        query: &LString,
        msg: &TT<WMsgEmbed>,
    ) -> Result<Highlighted, IoError> {
        match msg.view() {
            WTaggedTextView::Tag { a0: e, a1: a }
                if matches!(e.view(), WMsgEmbedView::Trace { .. }) =>
            {
                let WMsgEmbedView::Trace {
                    indent,
                    cls,
                    msg: tmsg,
                    collapsed,
                    children,
                } = e.view()
                else {
                    unreachable!()
                };
                let a = highlighted_of_interactive_message(a);
                let (hmsg, is_msg_highlighted) =
                    highlight_interactive_message_with_exprs(query, tmsg);
                let unchanged_children = || {
                    let children = trace_children_of_msg_embed(children);
                    let trace = HighlightedMsgEmbed::trace(
                        indent.clone(),
                        cls.clone(),
                        hmsg.clone(),
                        collapsed,
                        children,
                    );
                    Highlighted::mk(TT::tag(trace, a.clone()), is_msg_highlighted, true)
                };
                let expanded_children = |children: Vec<TT<HighlightedMsgEmbed>>| {
                    let trace = HighlightedMsgEmbed::trace(
                        indent.clone(),
                        cls.clone(),
                        hmsg.clone(),
                        false,
                        WStrictOrLazy::strict(LArray::from_vec(children)),
                    );
                    Highlighted::mk(TT::tag(trace, a.clone()), true, true)
                };
                match children.view() {
                    WStrictOrLazyView::Strict { a0: cs } => {
                        let mut highlighted = Vec::with_capacity(cs.len());
                        for c in cs.iter() {
                            highlighted.push(highlight_matches_aux(query, c)?);
                        }
                        // `highlighted.any (·.2)`: the second field, `isHighlighted`.
                        let any_highlighted = highlighted.iter().any(|h| h.is_highlighted());
                        if !any_highlighted {
                            return Ok(unchanged_children());
                        }
                        Ok(expanded_children(
                            highlighted.iter().map(|h| h.msg().clone()).collect(),
                        ))
                    }
                    WStrictOrLazyView::Lazy { a0: c } => {
                        use lean_types::lean::server::rpc::basic::WithRpcRefApi;
                        let lazy = c.val();
                        let indent = lazy.indent().clone();
                        let nctx = NamingContext::mk(Name::anonymous(), lean_types::List::nil());
                        let unfolded: Vec<(MessageData, bool)> = lazy
                            .children()
                            .iter()
                            .map(|child_ref| {
                                unfold_message_data_traces_containing(
                                    query,
                                    &indent,
                                    child_ref.val(),
                                    &nctx,
                                    None,
                                )
                            })
                            .collect();
                        let any_unfolded = unfolded.iter().any(|u| u.1);
                        if !any_unfolded {
                            return Ok(unchanged_children());
                        }
                        let mut msgs = Vec::with_capacity(unfolded.len());
                        for (m, _) in unfolded {
                            msgs.push(
                                crate::server::widget::interactive_diagnostic::msg_to_interactive(
                                    m,
                                    true,
                                    indent.clone(),
                                )?,
                            );
                        }
                        let mut out = Vec::with_capacity(msgs.len());
                        for m in &msgs {
                            out.push(highlight_matches_aux(query, m)?.msg().clone());
                        }
                        Ok(expanded_children(out))
                    }
                    _ => unreachable!(),
                }
            }
            WTaggedTextView::Append { a0: xs } => {
                let mut highlighted = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    highlighted.push(highlight_matches_aux(query, x)?);
                }
                let any_highlighted = highlighted.iter().any(|h| h.is_highlighted());
                let any_trace = highlighted.iter().any(|h| h.is_trace());
                if !any_trace {
                    let (m, is_highlighted) = highlight_interactive_message_with_exprs(query, msg);
                    return Ok(Highlighted::mk(m, is_highlighted, false));
                }
                let msgs = LArray::from_vec(highlighted.iter().map(|h| h.msg().clone()).collect());
                Ok(Highlighted::mk(TT::append(msgs), any_highlighted, true))
            }
            _ => {
                let (m, is_highlighted) = highlight_interactive_message_with_exprs(query, msg);
                Ok(Highlighted::mk(m, is_highlighted, false))
            }
        }
    }

    /// `highlightMatches params`: the RPC method highlighting `params.query` in `params.msg`.
    /// The private helpers' compiled entries (Lean/Server/FileWorker/WidgetRequests.lean).
    pub mod private_entries {
        use super::*;

        lean_obj::import! {
            pap fn highlight_go_pap(a: Obj, b: Obj, highlighted: Obj, highlight_tag: Obj) -> Closure = "l___private_Lean_Server_FileWorker_WidgetRequests_0__Lean_Widget_highlightTaggedText_go" / 6;
        }

        /// The compiled `toText : α → String`.
        fn to_text_of(to_text: &Obj) -> impl Fn(&Obj) -> LString + '_ {
            move |a| LString::from_obj(Closure::cast_ref(to_text).apply1(a.clone()))
        }
        /// The compiled `highlightTag t go : StateM TaggedTextHighlightState β`, given `go` (the
        /// compiled `highlightTaggedText.go` over the same `highlighted` and `highlightTag`).
        fn highlight_tag_of<'a>(
            highlighted: &'a Obj,
            highlight_tag: &'a Obj,
        ) -> impl Fn(&Obj, TaggedTextHighlightState) -> (Obj, TaggedTextHighlightState) + 'a
        {
            move |t, s| {
                let go = highlight_go_pap(
                    Obj::boxed(0),
                    Obj::boxed(0),
                    highlighted.clone(),
                    highlight_tag.clone(),
                );
                let r =
                    Closure::cast_ref(highlight_tag).apply3(t.clone(), go.into_obj(), s.into_obj());
                let p = Prod::<Obj, TaggedTextHighlightState>::from_obj(r);
                (p.fst().clone(), p.snd().clone())
            }
        }
        /// `findTaggedTextMatches query tt toText`.
        #[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.findTaggedTextMatches", erased = [0], red_arg(x1, x2, x3))]
        pub fn find_tagged_text_matches_e(
            query: LString,
            tt: TT<Obj>,
            to_text: Obj,
        ) -> LArray<PosRaw> {
            super::find_tagged_text_matches(&query, &tt, &to_text_of(&to_text))
        }
        /// `highlightTaggedText query tt highlighted toText highlightTag`.
        #[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightTaggedText", erased = [0, 1], red_arg(x2, x3, x4, x5, x6))]
        pub fn highlight_tagged_text_e(
            query: LString,
            tt: TT<Obj>,
            highlighted: Obj,
            to_text: Obj,
            highlight_tag: Obj,
        ) -> Prod<TT<Obj>, lean_types::Boxed<bool>> {
            let (tt, b) = super::highlight_tagged_text(
                &query,
                &tt,
                &highlighted,
                &to_text_of(&to_text),
                &highlight_tag_of(&highlighted, &highlight_tag),
            );
            Prod::new(tt, lean_types::Boxed::new(b))
        }
        /// `highlightTaggedText.go highlighted highlightTag tt` (in `StateM`: the pair).
        #[lean_obj::lean_export("_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightTaggedText.go", erased = [0, 1], red_arg(x2, x3, x4, x5))]
        pub fn highlight_tagged_text_go_e(
            highlighted: Obj,
            highlight_tag: Obj,
            tt: TT<Obj>,
            s: TaggedTextHighlightState,
        ) -> Obj {
            let (tt, s) = super::highlight_tagged_text_go(
                &tt,
                &highlighted,
                &highlight_tag_of(&highlighted, &highlight_tag),
                s,
            );
            Prod::new(tt, s).into_obj()
        }
        /// `highlightInteractiveMessageWithExprs.go e _` (in `StateM`: the pair).
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightInteractiveMessageWithExprs.go",
            boxed,
            red_arg(x0, x2)
        )]
        pub fn highlight_interactive_message_with_exprs_go_e(
            e: lean_types::lean::widget::interactive_diagnostic::MsgEmbed,
            _go: &Obj,
            s: TaggedTextHighlightState,
        ) -> Obj {
            let (r, s) = super::highlight_interactive_message_with_exprs_go(e.as_obj(), s);
            Prod::new(r, s).into_obj()
        }

        /// `makePopup.maybeWithoutTopLevelHighlight explicit tt`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.makePopup.maybeWithoutTopLevelHighlight",
            boxed
        )]
        pub fn maybe_without_top_level_highlight_e(
            explicit: bool,
            tt: &CodeWithInfos,
        ) -> CodeWithInfos {
            super::maybe_without_top_level_highlight(explicit, tt.clone())
        }
        /// `makePopup.ppExprForPopup e explicit`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.makePopup.ppExprForPopup",
            boxed
        )]
        pub fn pp_expr_for_popup_e(
            m: &mut MetaM<'_>,
            e: Expr,
            explicit: bool,
        ) -> Result<CodeWithInfos, Exception> {
            super::pp_expr_for_popup(m, e, explicit)
        }
        /// `makePopup.ppExprForPopupAux e explicit`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.makePopup.ppExprForPopupAux",
            boxed
        )]
        pub fn pp_expr_for_popup_aux_e(
            m: &mut MetaM<'_>,
            e: Expr,
            explicit: bool,
        ) -> Result<CodeWithInfos, Exception> {
            super::pp_expr_for_popup_aux(m, e, explicit)
        }
        /// `HighlightedCodeWithInfos.ofCodeWithInfos c`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.HighlightedCodeWithInfos.ofCodeWithInfos"
        )]
        pub fn of_code_with_infos_e(c: CodeWithInfos) -> TT<HighlightedSubexprInfo> {
            super::highlighted_code_of_code(&c)
        }
        /// `HighlightedMsgEmbed.traceChildrenOfMsgEmbed c`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.HighlightedMsgEmbed.traceChildrenOfMsgEmbed"
        )]
        pub fn trace_children_of_msg_embed_e(
            c: WStrictOrLazy<
                LArray<TT<WMsgEmbed>>,
                lean_types::lean::server::rpc::basic::WithRpcRef<LazyTraceChildren>,
            >,
        ) -> HlChildren {
            super::trace_children_of_msg_embed(&c)
        }
        /// `HighlightedMsgEmbed.ofMsgEmbed e`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.HighlightedMsgEmbed.ofMsgEmbed"
        )]
        pub fn of_msg_embed_e(e: WMsgEmbed) -> HighlightedMsgEmbed {
            super::highlighted_msg_embed_of(&e)
        }
        /// `HighlightedInteractiveMessage.ofInteractiveMessage msg`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.HighlightedInteractiveMessage.ofInteractiveMessage"
        )]
        pub fn of_interactive_message_e(msg: TT<WMsgEmbed>) -> TT<HighlightedMsgEmbed> {
            super::highlighted_of_interactive_message(&msg)
        }
        /// `highlightInteractiveMessageWithExprs query msg`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightInteractiveMessageWithExprs"
        )]
        pub fn highlight_interactive_message_with_exprs_e(
            query: LString,
            msg: TT<WMsgEmbed>,
        ) -> Prod<TT<HighlightedMsgEmbed>, lean_types::Boxed<bool>> {
            use lean_types::{BoxedApi as _, ProdApi as _};
            let (tt, b) = super::highlight_interactive_message_with_exprs(&query, &msg);
            Prod::new(tt, lean_types::Boxed::new(b))
        }
        /// `unfoldMessageDataTracesContaining query indent msg nctx ctx?` (`BaseIO`).
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.unfoldMessageDataTracesContaining",
            world,
            boxed
        )]
        pub fn unfold_message_data_traces_containing_e(
            query: LString,
            indent: Nat,
            msg: MessageData,
            nctx: NamingContext,
            ctx: LOption<MessageDataContext>,
        ) -> Prod<MessageData, lean_types::Boxed<bool>> {
            use lean_types::{BoxedApi as _, ProdApi as _};
            let (m, b) = super::unfold_message_data_traces_containing(
                &query,
                &indent,
                &msg,
                &nctx,
                ctx.get(),
            );
            Prod::new(m, lean_types::Boxed::new(b))
        }
        /// `highlightInteractiveMessageWithExprs.toText e`: an expression's text, nothing for the other
        /// embeddings.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightInteractiveMessageWithExprs.toText"
        )]
        pub fn to_text_e(e: WMsgEmbed) -> LString {
            match e.view() {
                WMsgEmbedView::Expr { a0 } => crate::server::widget::tagged_text::strip_tags(
                    ::lean_obj::Value::from_obj(::lean_obj::Value::into_obj(a0.clone())),
                ),
                _ => LString::new(""),
            }
        }
        /// `highlightMatchesAux query msg`.
        #[lean_obj::lean_export(
            "_private.Lean.Server.FileWorker.WidgetRequests.0.Lean.Widget.highlightMatchesAux",
            io,
            boxed
        )]
        pub fn highlight_matches_aux_e(
            query: LString,
            msg: TT<WMsgEmbed>,
        ) -> Result<Highlighted, IoError> {
            super::highlight_matches_aux(&query, &msg)
        }
    }

    #[lean_obj::lean_export("Lean.Widget.highlightMatches", io, boxed)]
    pub fn highlight_matches(
        params: lean_types::lean::server::file_worker::widget_requests::HighlightMatchesParams,
        _rc: &RequestContext,
    ) -> Result<Obj, RequestError> {
        use lean_types::lean::server::file_worker::widget_requests::HighlightMatchesParamsApi;
        let r = lift_io(highlight_matches_aux(params.query(), params.msg()))?;
        Ok(requests::request_task_pure(r.msg().clone().into_obj()))
    }
}

/// `instRpcEncodableHighlightedSubexprInfo`'s `rpcEncode` (`_lam_0`): a subexpression's info as
/// itself, `.highlighted` as `"highlighted"`.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableHighlightedSubexprInfo._lam_0")]
pub fn rpc_encode_highlighted_subexpr_info(
    v: lean_obj::Obj,
    store: lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    match v.ctor() {
        // `.subexpr info`: `rpcEncode info`.
        Some(c) => {
            let info = c.field(0).clone();
            let inst = crate::lean_globals::lean::widget::interactive_code::INST_RPC_ENCODABLE_SUBEXPR_INFO
                .get()
                .clone()
                .into_obj();
            let enc = lean_obj::closure::Closure::from_obj(
                inst.ctor().expect("RpcEncodable").field(0).clone(),
            );
            enc.apply2(info, store)
        }
        // `.highlighted`.
        None => lean_types::Prod::<lean_obj::Obj, lean_obj::Obj>::new(
            Json::str(lean_obj::LString::new("highlighted")).into_obj(),
            store,
        )
        .into_obj(),
    }
}

/// `instRpcEncodableHighlightedSubexprInfo`'s `rpcDecode` (`_lam_1`): `"highlighted"`, else a
/// subexpression's info.
#[lean_obj::lean_export("Lean.Widget.instRpcEncodableHighlightedSubexprInfo._lam_1", boxed)]
pub fn rpc_decode_highlighted_subexpr_info(
    j: lean_obj::Obj,
    store: &lean_obj::Obj,
) -> lean_obj::Obj {
    use lean_types::init::prelude::{Except, ExceptView};
    use lean_types::lean::data::json::basic::{Json, JsonView};
    if let JsonView::Str { s } = Json::cast_ref(&j).view()
        && s.as_str() == "highlighted"
    {
        return Except::<lean_obj::LString, lean_obj::Obj>::ok(lean_obj::Obj::boxed(1)).into_obj();
    }
    let inst = crate::lean_globals::lean::widget::interactive_code::INST_RPC_ENCODABLE_SUBEXPR_INFO
        .get()
        .clone()
        .into_obj();
    let dec =
        lean_obj::closure::Closure::from_obj(inst.ctor().expect("RpcEncodable").field(1).clone());
    let r = Except::<lean_obj::LString, lean_obj::Obj>::from_obj(dec.apply2(j, store.clone()));
    match r.view() {
        ExceptView::Ok { a0 } => Except::<lean_obj::LString, lean_obj::Obj>::ok(
            lean_obj::Obj::new_ctor(0, [a0.clone()], 0).finish(),
        )
        .into_obj(),
        ExceptView::Error { a0 } => {
            Except::<lean_obj::LString, lean_obj::Obj>::error(a0.clone()).into_obj()
        }
        _ => unreachable!(),
    }
}

/// `Lean.Widget.instRpcEncodableHighlightedSubexprInfo`: `RpcEncodable.mk` of the two.
#[lean_obj::lean_export(
    "Lean.Widget.instRpcEncodableHighlightedSubexprInfo",
    module = "Lean.Server.FileWorker.WidgetRequests"
)]
pub fn inst_rpc_encodable_highlighted_subexpr_info() -> lean_obj::Obj {
    let enc = crate::server::support::closure_fn(2, |a| {
        rpc_encode_highlighted_subexpr_info(a[0].clone(), a[1].clone())
    });
    let dec = crate::server::support::closure_fn(2, |a| {
        rpc_decode_highlighted_subexpr_info(a[0].clone(), &a[1])
    });
    lean_obj::Obj::new_ctor(0, [enc.into_obj(), dec.into_obj()], 0).finish()
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{ctor, obj};
    lean_obj::import! {
        pap fn p_l_lean_widget_instrpcencodablegetgotolocationparams_dec_00_x40_lean_server_fileworker_widgetrequests_1564534894_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableGetGoToLocationParams_dec_00___x40_Lean_Server_FileWorker_WidgetRequests_1564534894____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablegetgotolocationparams_enc_00_x40_lean_server_fileworker_widgetrequests_1564534894_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableGetGoToLocationParams_enc_00___x40_Lean_Server_FileWorker_WidgetRequests_1564534894____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablehighlightedmsgembed_dec_00_x40_lean_server_fileworker_widgetrequests_2377472685_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableHighlightedMsgEmbed_dec_00___x40_Lean_Server_FileWorker_WidgetRequests_2377472685____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablehighlightedmsgembed_enc_00_x40_lean_server_fileworker_widgetrequests_2377472685_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableHighlightedMsgEmbed_enc_00___x40_Lean_Server_FileWorker_WidgetRequests_2377472685____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodablehighlightmatchesparams_dec_00_x40_lean_server_fileworker_widgetrequests_4177755762_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableHighlightMatchesParams_dec_00___x40_Lean_Server_FileWorker_WidgetRequests_4177755762____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablehighlightmatchesparams_enc_00_x40_lean_server_fileworker_widgetrequests_4177755762_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableHighlightMatchesParams_enc_00___x40_Lean_Server_FileWorker_WidgetRequests_4177755762____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodableinfopopup_dec_00_x40_lean_server_fileworker_widgetrequests_2734021171_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInfoPopup_dec_00___x40_Lean_Server_FileWorker_WidgetRequests_2734021171____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodableinfopopup_enc_00_x40_lean_server_fileworker_widgetrequests_2734021171_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableInfoPopup_enc_00___x40_Lean_Server_FileWorker_WidgetRequests_2734021171____hygCtx___hyg_1_" / 2;
        pap fn p_l_lean_widget_instrpcencodablemsgtointeractive_dec_00_x40_lean_server_fileworker_widgetrequests_1923616455_hygctx_hyg_1_boxed_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgToInteractive_dec_00___x40_Lean_Server_FileWorker_WidgetRequests_1923616455____hygCtx___hyg_1____boxed" / 2;
        pap fn p_l_lean_widget_instrpcencodablemsgtointeractive_enc_00_x40_lean_server_fileworker_widgetrequests_1923616455_hygctx_hyg_1_0() -> lean_obj::closure::Closure = "l_Lean_Widget_instRpcEncodableMsgToInteractive_enc_00___x40_Lean_Server_FileWorker_WidgetRequests_1923616455____hygCtx___hyg_1_" / 2;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableGetGoToLocationParams", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instrpcencodablegetgotolocationparams "Lean.Widget.instRpcEncodableGetGoToLocationParams" = {
        let v1821_x_1 = obj(p_l_lean_widget_instrpcencodablegetgotolocationparams_dec_00_x40_lean_server_fileworker_widgetrequests_1564534894_hygctx_hyg_1_boxed_0());
        let v1821_x_2 = obj(p_l_lean_widget_instrpcencodablegetgotolocationparams_enc_00_x40_lean_server_fileworker_widgetrequests_1564534894_hygctx_hyg_1_boxed_0());
        ctor(0, [v1821_x_2.clone(), v1821_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableHighlightedMsgEmbed", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instrpcencodablehighlightedmsgembed "Lean.Widget.instRpcEncodableHighlightedMsgEmbed" = {
        let v1827_x_1 = obj(p_l_lean_widget_instrpcencodablehighlightedmsgembed_dec_00_x40_lean_server_fileworker_widgetrequests_2377472685_hygctx_hyg_1_boxed_0());
        let v1827_x_2 = obj(p_l_lean_widget_instrpcencodablehighlightedmsgembed_enc_00_x40_lean_server_fileworker_widgetrequests_2377472685_hygctx_hyg_1_0());
        ctor(0, [v1827_x_2.clone(), v1827_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableHighlightMatchesParams", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instrpcencodablehighlightmatchesparams "Lean.Widget.instRpcEncodableHighlightMatchesParams" = {
        let v1830_x_1 = obj(p_l_lean_widget_instrpcencodablehighlightmatchesparams_dec_00_x40_lean_server_fileworker_widgetrequests_4177755762_hygctx_hyg_1_boxed_0());
        let v1830_x_2 = obj(p_l_lean_widget_instrpcencodablehighlightmatchesparams_enc_00_x40_lean_server_fileworker_widgetrequests_4177755762_hygctx_hyg_1_0());
        ctor(0, [v1830_x_2.clone(), v1830_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableInfoPopup", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instrpcencodableinfopopup "Lean.Widget.instRpcEncodableInfoPopup" = {
        let v1833_x_1 = obj(p_l_lean_widget_instrpcencodableinfopopup_dec_00_x40_lean_server_fileworker_widgetrequests_2734021171_hygctx_hyg_1_boxed_0());
        let v1833_x_2 = obj(p_l_lean_widget_instrpcencodableinfopopup_enc_00_x40_lean_server_fileworker_widgetrequests_2734021171_hygctx_hyg_1_0());
        ctor(0, [v1833_x_2.clone(), v1833_x_1.clone()], 0).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Widget.instRpcEncodableMsgToInteractive", module = "Lean.Server.FileWorker.WidgetRequests")] pub c_l_lean_widget_instrpcencodablemsgtointeractive "Lean.Widget.instRpcEncodableMsgToInteractive" = {
        let v1851_x_1 = obj(p_l_lean_widget_instrpcencodablemsgtointeractive_dec_00_x40_lean_server_fileworker_widgetrequests_1923616455_hygctx_hyg_1_boxed_0());
        let v1851_x_2 = obj(p_l_lean_widget_instrpcencodablemsgtointeractive_enc_00_x40_lean_server_fileworker_widgetrequests_1923616455_hygctx_hyg_1_0());
        ctor(0, [v1851_x_2.clone(), v1851_x_1.clone()], 0).finish()
    } }
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "widget_requests/derived.rs"]
pub mod derived;
