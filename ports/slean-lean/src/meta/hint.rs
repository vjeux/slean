//! Port of Lean v4.37.0's `src/Lean/Meta/Hint.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API, first part: the inline diffs of suggestions (`readableDiff` and its
//! helpers, `mkDiffString`), over `Diff.diff` (`crate::meta::util_diff`, for words and characters).
//! Also `mkDiffJson`, `MessageData.hint` and the suggestion message itself
//! (`mkSuggestionsMessage`: the code actions' info leaves and the `[apply]` or diff widgets).

#![forbid(unsafe_code)]

#[allow(unused_imports)]
use crate::core::rt::views::*;
use lean_obj::{LArray, LString, Obj, Value};
use lean_types::lean::util::diff::Action;
use lean_types::{Boxed, Prod};

type Edit = Prod<Boxed<Action>, LString>;

fn action_of(b: &Boxed<Action>) -> Action {
    b.get()
}

/// `joinEdits ds`: consecutive edits of one kind grouped.
fn join_edits<T: Clone>(ds: &[(Action, T)]) -> Vec<(Action, Vec<T>)> {
    let mut acc: Vec<(Action, Vec<T>)> = Vec::new();
    for (act, c) in ds {
        match acc.last_mut() {
            Some((a, cs)) if *a == *act => cs.push(c.clone()),
            _ => acc.push((*act, vec![c.clone()])),
        }
    }
    acc
}

fn chars_of(s: &str) -> LArray<Boxed<u32>> {
    LArray::from_vec(s.chars().map(|c| Boxed::new(c as u32)).collect())
}

/// `Diff.diff` on the characters of two strings, as `(action, char)` pairs.
fn char_diff_raw(s: &str, t: &str) -> Vec<(Action, char)> {
    let a: Vec<char> = s.chars().collect();
    let b: Vec<char> = t.chars().collect();
    crate::meta::util_diff::diff(&a, &b)
}

/// `joinCharDiff d`.
fn join_char_diff(d: &[(Action, char)]) -> Vec<(Action, String)> {
    join_edits(d)
        .into_iter()
        .map(|(a, cs)| (a, cs.into_iter().collect()))
        .collect()
}

/// `mkWhitespaceDiff oldWs newWs`.
fn mk_whitespace_diff(old_ws: &str, new_ws: &str) -> Vec<(Action, String)> {
    if !old_ws.contains('\n') {
        join_char_diff(&char_diff_raw(old_ws, new_ws))
    } else {
        vec![(Action::Skip, new_ws.to_string())]
    }
}

/// `Char.isWhitespace`.
fn is_whitespace(c: char) -> bool {
    c == ' ' || c == '\t' || c == '\r' || c == '\n'
}

/// `splitWords s`: the words and the whitespace runs between them (one more word than runs).
fn split_words(s: &str) -> (Vec<String>, Vec<String>) {
    let mut words = Vec::new();
    let mut wss = Vec::new();
    let mut b = 0;
    let mut i = 0;
    let bytes = s.as_bytes();
    while i < s.len() {
        let c = s[i..].chars().next().expect("in bounds");
        if is_whitespace(c) {
            let mut j = i;
            while j < s.len() && is_whitespace(bytes[j] as char) {
                j += 1;
            }
            words.push(s[b..i].to_string());
            wss.push(s[i..j].to_string());
            b = j;
            i = j;
        } else {
            i += c.len_utf8();
        }
    }
    words.push(s[b..i].to_string());
    (words, wss)
}

fn get_or_panic(v: &[String], i: usize) -> String {
    match v.get(i) {
        Some(s) => s.clone(),
        None => lean_types::externs::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(LString::new("")),
            LString::new("Error: index out of bounds"),
        )
        .as_str()
        .to_string(),
    }
}

/// `readableDiff.splitWordsAux s b i r ws` (positions are byte offsets, `String.Pos.Raw`).
fn split_words_aux(
    s: &LString,
    b: lean_types::init::prelude::PosRaw,
    i: lean_types::init::prelude::PosRaw,
    r: LArray<LString>,
    ws: LArray<LString>,
) -> Prod<LArray<LString>, LArray<LString>> {
    use lean_types::init::prelude::{PosRaw, PosRawApi as _};
    let text = s.as_str();
    let pos = |p: &PosRaw| {
        usize::try_from(p.byte_idx().to_u64().unwrap_or(u64::MAX)).unwrap_or(usize::MAX)
    };
    let mk = |n: usize| PosRaw::mk(lean_obj::Nat::from_u64(n as u64));
    let (mut b, mut i) = (b, i);
    let (mut r, mut ws): (Vec<LString>, Vec<LString>) =
        (r.iter().cloned().collect(), ws.iter().cloned().collect());
    loop {
        let at = pos(&i);
        if at >= text.len() {
            r.push(slean_rt::string::utf8_extract(
                s,
                ::lean_obj::retype_ref(&b),
                ::lean_obj::retype_ref(&i),
            ));
            return Prod::new(LArray::from_vec(r), LArray::from_vec(ws));
        }
        // `i.get s` on a char boundary (as splitWords' scan stays).
        let c = text[at..].chars().next().unwrap_or('A');
        if is_whitespace(c) {
            let end = text[at..]
                .char_indices()
                .find(|(_, c)| !is_whitespace(*c))
                .map_or(text.len(), |(k, _)| at + k);
            let i2 = mk(end);
            r.push(slean_rt::string::utf8_extract(
                s,
                ::lean_obj::retype_ref(&b),
                ::lean_obj::retype_ref(&i),
            ));
            ws.push(slean_rt::string::utf8_extract(
                s,
                ::lean_obj::retype_ref(&i),
                ::lean_obj::retype_ref(&i2),
            ));
            b = i2.clone();
            i = i2;
        } else {
            i = mk(at + c.len_utf8());
        }
    }
}

/// `readableDiff.wordDiff s s'`.
fn word_diff(s: &str, t: &str) -> Vec<(Action, String)> {
    let (words, wss) = split_words(s);
    let (words2, wss2) = split_words(t);
    let a: Vec<String> = words.iter().map(|w| w.to_string()).collect();
    let b: Vec<String> = words2.iter().map(|w| w.to_string()).collect();
    let diff: Vec<(Action, String)> = crate::meta::util_diff::diff(&a, &b);
    let mut with_ws: Vec<(Action, String)> = Vec::new();
    let (mut wss_idx, mut wss2_idx) = (0usize, 0usize);
    let mut in_subst = false;
    for diff_idx in 0..diff.len() {
        let (a1, s1) = diff[diff_idx].clone();
        with_ws.push((a1, s1));
        let Some((a2, _)) = diff.get(diff_idx + 1) else {
            continue;
        };
        match (a1, *a2) {
            (Action::Skip, Action::Delete) => {
                let ws = get_or_panic(&wss, wss_idx);
                let ws_diff = match wss2.get(wss2_idx) {
                    Some(ws2) => mk_whitespace_diff(&ws, ws2),
                    None => vec![(Action::Delete, ws)],
                };
                with_ws.extend(ws_diff);
                wss_idx += 1;
                wss2_idx += 1;
            }
            (Action::Skip, Action::Skip) | (Action::Skip, Action::Insert) => {
                let ws2 = get_or_panic(&wss2, wss2_idx);
                let ws_diff = match wss.get(wss_idx) {
                    Some(ws) => mk_whitespace_diff(ws, &ws2),
                    None => vec![(Action::Insert, ws2)],
                };
                with_ws.extend(ws_diff);
                wss_idx += 1;
                wss2_idx += 1;
            }
            (Action::Insert, Action::Insert) => {
                let ws = get_or_panic(&wss2, wss2_idx);
                with_ws.push((Action::Insert, ws));
                wss2_idx += 1;
            }
            (Action::Insert, Action::Skip) => {
                let ws2 = get_or_panic(&wss2, wss2_idx);
                let ws_diff = if in_subst {
                    mk_whitespace_diff(&get_or_panic(&wss, wss_idx), &ws2)
                } else {
                    vec![(Action::Insert, ws2)]
                };
                with_ws.extend(ws_diff);
                wss2_idx += 1;
                if in_subst {
                    wss_idx += 1;
                }
                in_subst = false;
            }
            (Action::Delete, Action::Delete) => {
                let ws = get_or_panic(&wss, wss_idx);
                with_ws.push((Action::Delete, ws));
                wss_idx += 1;
            }
            (Action::Delete, Action::Skip) => {
                let ws = get_or_panic(&wss, wss_idx);
                if !(in_subst || ws.contains('\n')) {
                    with_ws.push((Action::Delete, ws));
                    wss_idx += 1;
                }
                if in_subst {
                    wss2_idx += 1;
                }
                in_subst = false;
            }
            (Action::Insert, Action::Delete) | (Action::Delete, Action::Insert) => {
                in_subst = true;
            }
        }
    }
    join_edits(&with_ws)
        .into_iter()
        .map(|(a, ss)| (a, ss.concat()))
        .collect()
}

/// `readableDiff s s' granularity` (`DiffGranularity`: auto, char, word, all, none).
pub fn readable_diff(s: &str, t: &str, granularity: u8) -> Vec<(Action, String)> {
    let char_diff = || join_char_diff(&char_diff_raw(s, t));
    let max_diff = || {
        vec![
            (Action::Delete, s.to_string()),
            (Action::Insert, t.to_string()),
        ]
    };
    match granularity {
        4 => vec![(Action::Insert, t.to_string())],
        1 => char_diff(),
        2 => word_diff(s, t),
        3 => max_diff(),
        _ => {
            let (ls, lt) = (s.chars().count(), t.chars().count());
            let min_length = ls.min(lt);
            let max_char_diff_distance = min_length / 5;
            let max_word_diff_distance = min_length / 2 + ls.max(lt) / 2;
            let raw = char_diff_raw(s, t);
            let approx_edit_distance = raw.iter().filter(|(a, _)| *a != Action::Skip).count();
            let char_arr_diff = join_edits(&raw);
            if char_arr_diff.len() <= 3 || approx_edit_distance <= max_char_diff_distance {
                char_arr_diff
                    .into_iter()
                    .map(|(a, cs)| (a, cs.into_iter().collect()))
                    .collect()
            } else if approx_edit_distance <= max_word_diff_distance {
                word_diff(s, t)
            } else {
                max_diff()
            }
        }
    }
}

/// `mkDiffString ds`.
pub fn mk_diff_string(ds: &[(Action, String)]) -> String {
    let mut out = String::new();
    for (a, s) in ds {
        match a {
            Action::Insert => s.chars().for_each(|c| {
                out.push(c);
                out.push('\u{0332}');
            }),
            Action::Delete => s.chars().for_each(|c| {
                out.push(c);
                out.push('\u{0335}');
            }),
            Action::Skip => out.push_str(s),
        }
    }
    out
}

fn to_lean(v: Vec<(Action, String)>) -> LArray<Edit> {
    LArray::from_vec(
        v.into_iter()
            .map(|(a, s)| Prod::new(Boxed::new(a), LString::new(&s)))
            .collect(),
    )
}

fn of_lean(ds: &LArray<Edit>) -> Vec<(Action, String)> {
    ds.iter()
        .map(|p| (action_of(p.fst()), p.snd().as_str().to_string()))
        .collect()
}

/// `mkDiffJson ds`: `[{type, text}, …]` with `insertion`, `deletion` or `unchanged`.
pub fn mk_diff_json(ds: &[(Action, String)]) -> lean_types::lean::data::json::basic::Json {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    let items: Vec<Json> = ds
        .iter()
        .map(|(a, s)| {
            let ty = match a {
                Action::Insert => "insertion",
                Action::Delete => "deletion",
                Action::Skip => "unchanged",
            };
            let fields = lean_types::List::from_vec(vec![
                Prod::new(LString::new("type"), Json::str(LString::new(ty))),
                Prod::new(LString::new("text"), Json::str(LString::new(s))),
            ]);
            crate::data::data::json::mk_obj(&fields)
        })
        .collect();
    Json::arr(LArray::from_vec(items))
}

/// `hint.hint suggestions ref? codeActionPrefix? forceList` (`Lean.MessageData.hint`).
pub fn message_data_hint(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    hint: lean_types::lean::message::MessageData,
    suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>,
    ref_q: Option<lean_types::init::prelude::Syntax>,
    code_action_prefix_q: lean_types::Option<LString>,
    force_list: bool,
) -> crate::core::rt::core_m::CoreResult<lean_types::lean::message::MessageData> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    let r#ref = ref_q.unwrap_or_else(|| m.ref_());
    let suggs = mk_suggestions_message(m, suggestions, r#ref, code_action_prefix_q, force_list)?;
    let msg = MessageData::compose(
        MessageData::compose(crate::core::rt::message::of_str("\n\nHint: "), hint),
        suggs,
    );
    Ok(MessageData::tagged(
        Name::str(Name::anonymous(), LString::new("hint")),
        msg,
    ))
}

lean_obj::global! {
    /// `TypeName TryThisInfo`'s instance (`Lean.Meta.TryThis`), the type tag of the code action's
    /// `Dynamic`.
    pub static TRY_THIS_INFO_TYPE_NAME: Obj = "l_Lean_Meta_Tactic_TryThis_instImpl_00___x40_Lean_Meta_TryThis_3141183573____hygCtx___hyg_12_";
    /// `textInsertionWidget`.
    pub static TEXT_INSERTION_WIDGET: Obj = "l_Lean_Meta_Hint_textInsertionWidget";
    /// `tryThisDiffWidget`.
    pub static TRY_THIS_DIFF_WIDGET: Obj = "l_Lean_Meta_Hint_tryThisDiffWidget";
}

lean_obj::import! {
    /// `toMessageData s` (`instToMessageDataSuggestion`: `toMessageData s.toTryThisSuggestion`).
    fn suggestion_to_message_data(s: Obj) -> lean_types::lean::message::MessageData = "l_Lean_Meta_Hint_instToMessageDataSuggestion___lam__0";
}

/// `name.str`s of `a.b.c`.
pub(crate) fn mk_name(parts: &[&str]) -> lean_types::init::prelude::Name {
    use lean_types::init::prelude::Name;
    parts
        .iter()
        .fold(Name::anonymous(), |n, p| Name::str(n, LString::new(p)))
}

/// `MessageData.ofWidget { id, javascriptHash := w.javascriptHash, props := return json } alt`.
pub(crate) fn widget_message(
    id: lean_types::init::prelude::Name,
    widget: &Obj,
    json: lean_types::lean::data::json::basic::Json,
    alt: lean_types::lean::message::MessageData,
) -> lean_types::lean::message::MessageData {
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::lean::widget::types::{WidgetInstance, WidgetInstanceApi as _};
    let hash = widget.ctor().expect("a Widget.Module").u64(0);
    let wi = WidgetInstance::mk(id, hash, widget_props(json).into_obj());
    MessageData::of_widget(wi, alt)
}

/// `MessageData.ofFormat (Format.text s)`: a string as a widget's alternative text.
pub(crate) fn of_text(s: LString) -> lean_types::lean::message::MessageData {
    use lean_types::init::data::format::basic::{Format, FormatApi as _};
    crate::data::vocab::message::message_of_format(Format::text(s))
}

/// `(key, v)` of a `json%` object.
pub(crate) fn json_field(
    key: &str,
    v: lean_types::lean::data::json::basic::Json,
) -> Prod<LString, lean_types::lean::data::json::basic::Json> {
    Prod::new(LString::new(key), v)
}

/// `mkSuggestionsMessage suggestions ref codeActionPrefix? forceList`: each suggestion with a range
/// as an info leaf for its code action (`TryThisInfo`) and a message: an `[apply]` link to its
/// text, or an inline diff against the replaced text (`tryThisDiffWidget`), listed with bullets
/// when there are several or `forceList`.
pub fn mk_suggestions_message(
    m: &mut crate::core::rt::core_m::CoreM<'_>,
    suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>,
    r#ref: lean_types::init::prelude::Syntax,
    code_action_prefix_q: lean_types::Option<LString>,
    force_list: bool,
) -> crate::core::rt::core_m::CoreResult<lean_types::lean::message::MessageData> {
    use lean_types::lean::data::json::basic::{Json, JsonApi as _};
    use lean_types::lean::data::lsp::basic::TextEditApi as _;
    use lean_types::lean::elab::info_tree::types::{
        CustomInfo, CustomInfoApi as _, Info, InfoApi as _,
    };
    use lean_types::lean::message::{MessageData, MessageDataApi as _};
    use lean_types::lean::meta::hint::{DiffGranularity, SuggestionApi as _};
    use lean_types::lean::meta::try_this::{SuggestionApi as _, TryThisInfo, TryThisInfoApi as _};
    use lean_types::lean::syntax::RangeApi as _;
    let smd =
        |s: &str| crate::data::vocab::message_format::string_to_message_data_port(LString::new(s));
    let ref_range = crate::data::vocab::syntax::get_range_q(&r#ref, false);
    let mut msg = smd("");
    for suggestion in suggestions.iter() {
        let span = suggestion
            .span_q()
            .get()
            .cloned()
            .unwrap_or_else(|| r#ref.clone());
        let Some(range) = crate::data::vocab::syntax::get_range_q(&span, false)
            .get()
            .cloned()
        else {
            continue;
        };
        let tts = suggestion.to_try_this_suggestion().clone();
        let edit = crate::meta::try_this::exports::process_edit(m, tts.clone(), range.clone())?;
        let suggestion_text = edit.new_text().clone();
        let info_ref = crate::data::vocab::syntax::of_range(
            ref_range.get().cloned().unwrap_or_else(|| range.clone()),
            true,
        );
        let code_action_title = match tts.to_code_action_title_q().get() {
            Some(f) => LString::from_obj(
                lean_obj::closure::Closure::from_obj(f.clone())
                    .apply1(suggestion_text.clone().into_obj()),
            ),
            None => {
                let prefix = code_action_prefix_q
                    .get()
                    .map_or_else(|| "Try this: ".to_string(), |p| p.as_str().to_string());
                LString::new(&(prefix + suggestion_text.as_str()))
            }
        };
        let tti = TryThisInfo::mk(edit.clone(), code_action_title, tts.clone());
        let dynamic = Obj::new_ctor(
            0,
            [TRY_THIS_INFO_TYPE_NAME.get().clone(), tti.into_obj()],
            0,
        )
        .finish();
        crate::meta::info_core::push_info_leaf_core(
            m,
            Info::of_custom_info(CustomInfo::mk(info_ref, dynamic)),
        );
        let source = || {
            use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
            use lean_types::lean::data::position::FileMapApi as _;
            m.ctx().to_cold().file_map().source().clone()
        };
        let mut edits: Vec<(Action, String)> = match tts.message_data_q().get() {
            Some(md) => {
                let f = crate::data::vocab::message_format::message_format(
                    md.clone(),
                    lean_types::Option::none(),
                );
                let s = slean_init::core_data::init::data::format::basic::pretty(
                    f,
                    slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
                    lean_obj::Nat::from_u64(0),
                    lean_obj::Nat::from_u64(0),
                );
                vec![(Action::Insert, s.as_str().to_string())]
            }
            None => {
                let contents = slean_rt::string::utf8_extract(
                    &source(),
                    ::lean_obj::retype_ref(range.start()),
                    ::lean_obj::retype_ref(range.stop()),
                );
                readable_diff(
                    contents.as_str(),
                    suggestion_text.as_str(),
                    suggestion.diff_granularity() as u8,
                )
            }
        };
        if let Some(preview) = suggestion.preview_span_q().get().and_then(|s| {
            crate::data::vocab::syntax::get_range_q(s, false)
                .get()
                .cloned()
        }) && crate::data::vocab::syntax::range_includes(&preview, &range, false, false)
        {
            let src = source();
            if preview.start().byte_idx() < range.start().byte_idx() {
                let pre = slean_rt::string::utf8_extract(
                    &src,
                    ::lean_obj::retype_ref(preview.start()),
                    ::lean_obj::retype_ref(range.start()),
                );
                edits.insert(0, (Action::Skip, pre.as_str().to_string()));
            }
            if range.stop().byte_idx() < preview.stop().byte_idx() {
                let post = slean_rt::string::utf8_extract(
                    &src,
                    ::lean_obj::retype_ref(range.stop()),
                    ::lean_obj::retype_ref(preview.stop()),
                );
                edits.push((Action::Skip, post.as_str().to_string()));
            }
        }
        let pre_info = tts
            .pre_info_q()
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new(""));
        let post_info = tts
            .post_info_q()
            .get()
            .cloned()
            .unwrap_or_else(|| LString::new(""));
        let granularity_none = suggestion.diff_granularity() == DiffGranularity::None;
        let is_diff = (!granularity_none && tts.message_data_q().get().is_none())
            || suggestion.preview_span_q().get().is_some();
        let range_json =
            ::lean_types::lean::data::lsp::basic_aux::lean_lsp_inst_to_json_range_to_json::<
                crate::data::derive_rt::Rt,
            >(edit.range().clone());
        let suggestion_msg = if !is_diff {
            let accept = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
                json_field("kind", Json::str(LString::new("text"))),
                json_field("hoverText", Json::str(LString::new("Apply suggestion"))),
                json_field("linkText", Json::str(LString::new("[apply]"))),
            ]));
            let json = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
                json_field("range", range_json),
                json_field("suggestion", Json::str(suggestion_text.clone())),
                json_field("acceptSuggestionProps", accept),
            ]));
            let apply = widget_message(
                mk_name(&["Lean", "Meta", "Hint", "textInsertionWidget"]),
                TEXT_INSERTION_WIDGET.get(),
                json,
                of_text(LString::new("[apply]")),
            );
            let mut out = MessageData::compose(smd("\n"), apply);
            out = MessageData::compose(out, smd(" "));
            out = MessageData::compose(
                out,
                crate::data::vocab::message_format::string_to_message_data_port(pre_info),
            );
            out = MessageData::compose(
                out,
                suggestion_to_message_data(suggestion.clone().into_obj()),
            );
            MessageData::compose(
                out,
                crate::data::vocab::message_format::string_to_message_data_port(post_info),
            )
        } else {
            let diff_json = mk_diff_json(&edits);
            let json = crate::data::data::json::mk_obj(&lean_types::List::from_vec(vec![
                json_field("diff", diff_json),
                json_field("suggestion", Json::str(suggestion_text.clone())),
                json_field("range", range_json),
            ]));
            let diff_string = if granularity_none {
                LString::new(&edits.iter().map(|(_, s)| s.as_str()).collect::<String>())
            } else {
                LString::new(&mk_diff_string(&edits))
            };
            let widget = widget_message(
                mk_name(&["Lean", "Meta", "Hint", "tryThisDiffWidget"]),
                TRY_THIS_DIFF_WIDGET.get(),
                json,
                of_text(diff_string),
            );
            let inner = MessageData::compose(
                MessageData::compose(
                    crate::data::vocab::message_format::string_to_message_data_port(pre_info),
                    widget,
                ),
                crate::data::vocab::message_format::string_to_message_data_port(post_info),
            );
            if suggestions.len() == 1 && !force_list {
                MessageData::compose(smd("\n"), inner)
            } else {
                MessageData::compose(
                    smd("\n"),
                    MessageData::nest(
                        lean_obj::Nat::from_u64(2),
                        MessageData::compose(smd("• "), inner),
                    ),
                )
            }
        };
        msg = MessageData::compose(msg, crate::data::vocab::message::nest_d(suggestion_msg));
    }
    Ok(msg)
}

/// The compiled entries.
pub mod exports {

    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffJson")]
    pub fn mk_diff_json(ds: LArray<Edit>) -> lean_types::lean::data::json::basic::Json {
        super::mk_diff_json(&of_lean(&ds))
    }
    #[lean_obj::lean_export("Lean.MessageData.hint", boxed, slot)]
    pub fn message_data_hint(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        hint: lean_types::lean::message::MessageData,
        suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>,
        ref_q: lean_types::Option<lean_types::init::prelude::Syntax>,
        code_action_prefix_q: lean_types::Option<LString>,
        force_list: bool,
    ) -> crate::core::rt::core_m::CoreResult<lean_types::lean::message::MessageData> {
        super::message_data_hint(
            m,
            hint,
            suggestions,
            ref_q.get().cloned(),
            code_action_prefix_q,
            force_list,
        )
    }
    use super::*;

    #[lean_obj::lean_export("Lean.Meta.Hint.readableDiff", boxed, repr(x2 = u8))]
    pub fn readable_diff(
        s: LString,
        t: LString,
        granularity: lean_types::lean::meta::hint::DiffGranularity,
    ) -> LArray<Edit> {
        to_lean(super::readable_diff(
            s.as_str(),
            t.as_str(),
            granularity as u8,
        ))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffString")]
    pub fn mk_diff_string(ds: LArray<Edit>) -> LString {
        LString::new(&super::mk_diff_string(&of_lean(&ds)))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.splitWords",
        boxed
    )]
    pub fn split_words(s: &LString) -> Prod<LArray<LString>, LArray<LString>> {
        let (w, ws) = super::split_words(s.as_str());
        Prod::new(
            LArray::from_vec(w.iter().map(|x| LString::new(x)).collect()),
            LArray::from_vec(ws.iter().map(|x| LString::new(x)).collect()),
        )
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.mkWhitespaceDiff"
    )]
    pub fn mk_whitespace_diff(old_ws: LString, new_ws: LString) -> LArray<Edit> {
        to_lean(super::mk_whitespace_diff(old_ws.as_str(), new_ws.as_str()))
    }
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.wordDiff",
        boxed
    )]
    pub fn word_diff(s: &LString, t: &LString) -> LArray<Edit> {
        to_lean(super::word_diff(s.as_str(), t.as_str()))
    }
    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.charDiff")]
    pub fn char_diff(s: LString, t: LString) -> LArray<Edit> {
        to_lean(super::join_char_diff(&char_diff_raw(
            s.as_str(),
            t.as_str(),
        )))
    }
    #[lean_obj::lean_export("Lean.Meta.Hint.mkSuggestionsMessage", boxed)]
    pub fn mk_suggestions_message(
        m: &mut crate::core::rt::core_m::CoreM<'_>,
        suggestions: &LArray<lean_types::lean::meta::hint::Suggestion>,
        r#ref: lean_types::init::prelude::Syntax,
        code_action_prefix_q: lean_types::Option<LString>,
        force_list: bool,
    ) -> crate::core::rt::core_m::CoreResult<lean_types::lean::message::MessageData> {
        super::mk_suggestions_message(m, suggestions, r#ref, code_action_prefix_q, force_list)
    }
    /// `readableDiff.splitChars s`.
    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.splitChars")]
    pub fn split_chars(s: LString) -> LArray<Boxed<u32>> {
        chars_of(s.as_str())
    }
    /// `readableDiff.maxDiff`: `#[(.delete, s), (.insert, s')]`.
    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.maxDiff")]
    pub fn max_diff(s: LString, t: LString) -> LArray<Edit> {
        to_lean(vec![
            (Action::Delete, s.as_str().to_string()),
            (Action::Insert, t.as_str().to_string()),
        ])
    }
    /// `readableDiff.joinEdits ds`: consecutive edits of one kind grouped (`α` erased).
    #[lean_obj::lean_export("_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.joinEdits", erased = [0], boxed, red_arg(x1 borrowed), red_arg_boxed)]
    pub fn join_edits(
        ds: &LArray<Prod<Boxed<Action>, Obj>>,
    ) -> LArray<Prod<Boxed<Action>, LArray<Obj>>> {
        let v: Vec<(Action, Obj)> = ds
            .iter()
            .map(|p| (action_of(p.fst()), p.snd().clone()))
            .collect();
        LArray::from_vec(
            super::join_edits(&v)
                .into_iter()
                .map(|(a, cs)| Prod::new(Boxed::new(a), LArray::from_vec(cs)))
                .collect(),
        )
    }
    /// `readableDiff.joinCharDiff d`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.joinCharDiff",
        boxed
    )]
    pub fn join_char_diff(d: &LArray<Prod<Boxed<Action>, Boxed<u32>>>) -> LArray<Edit> {
        let v: Vec<(Action, char)> = d
            .iter()
            .map(|p| {
                (
                    action_of(p.fst()),
                    char::from_u32(p.snd().get()).unwrap_or('A'),
                )
            })
            .collect();
        to_lean(super::join_char_diff(&v))
    }
    /// `readableDiff.splitWordsAux s b i r ws`: the words of `s` from `b` and the whitespace runs
    /// between them, scanning from `i`.
    #[lean_obj::lean_export(
        "_private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.splitWordsAux",
        boxed
    )]
    pub fn split_words_aux(
        s: &LString,
        b: lean_types::init::prelude::PosRaw,
        i: lean_types::init::prelude::PosRaw,
        r: LArray<LString>,
        ws: LArray<LString>,
    ) -> Prod<LArray<LString>, LArray<LString>> {
        super::split_words_aux(s, b, i, r, ws)
    }
}

#[allow(dead_code)]
fn _unused(_: Obj) -> Option<LArray<Obj>> {
    None.map(Value::from_obj)
}

/// `return json` in `StateM Server.RpcObjectStore` (`fun s => (json, s)`): a widget's props.
fn widget_props(json: lean_types::lean::data::json::basic::Json) -> lean_obj::closure::Closure {
    lean_obj::closure::Closure::from_fn_with(vec![json.into_obj()], 1, |caps, mut args| {
        let s = args.pop().expect("the object store");
        lean_types::Prod::new(caps[0].clone(), s).into_obj()
    })
}

/// This module's closed constants (spec 016): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::{boxed, ctor, s};
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Hint.textInsertionWidget", module = "Lean.Meta.Hint")] pub c_l_lean_meta_hint_textinsertionwidget "Lean.Meta.Hint.textInsertionWidget" = {
        let v981_x_1 = 14102652505372521831u64;
        let v981_x_2 = s("\nimport * as React from 'react';\nimport { EditorContext, EnvPosContext } from '@leanprover/infoview';\n\nconst e = React.createElement;\nexport default function ({ range, suggestion, acceptSuggestionProps }) {\n  const pos = React.useContext(EnvPosContext)\n  const editorConnection = React.useContext(EditorContext)\n  function onClick() {\n    editorConnection.api.applyEdit({\n      changes: { [pos.uri]: [{ range, newText: suggestion }] }\n    })\n  }\n\n  if (acceptSuggestionProps.kind === 'text') {\n    return e('span', {\n        onClick,\n        title: acceptSuggestionProps.hoverText,\n        className: 'link pointer dim font-code',\n        style: { color: 'var(--vscode-textLink-foreground)' }\n      },\n      acceptSuggestionProps.linkText)\n  } else if (acceptSuggestionProps.kind === 'icon') {\n    if (acceptSuggestionProps.gaps) {\n      const icon = e('span', {\n        className: `codicon codicon-${acceptSuggestionProps.codiconName}`,\n        style: {\n          verticalAlign: 'sub',\n          fontSize: 'var(--vscode-editor-font-size)'\n        }\n      })\n      return e('span', {\n        onClick,\n        title: acceptSuggestionProps.hoverText,\n        className: `link pointer dim font-code`,\n        style: { color: 'var(--vscode-textLink-foreground)' }\n      }, ' ', icon, ' ')\n    } else {\n      return e('span', {\n        onClick,\n        title: acceptSuggestionProps.hoverText,\n        className: `link pointer dim font-code codicon codicon-${acceptSuggestionProps.codiconName}`,\n        style: {\n          color: 'var(--vscode-textLink-foreground)',\n          verticalAlign: 'sub',\n          fontSize: 'var(--vscode-editor-font-size)'\n        }\n      })\n    }\n\n  }\n  throw new Error('Unexpected `acceptSuggestionProps` kind: ' + acceptSuggestionProps.kind)\n}");
        ctor(0, [v981_x_2.clone()], 8).u64(0, v981_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.Meta.Hint.tryThisDiffWidget", module = "Lean.Meta.Hint")] pub c_l_lean_meta_hint_trythisdiffwidget "Lean.Meta.Hint.tryThisDiffWidget" = {
        let v983_x_1 = 6746466929124820407u64;
        let v983_x_2 = s("\nimport * as React from 'react';\nimport { EditorContext, EnvPosContext } from '@leanprover/infoview';\n\nconst e = React.createElement;\nexport default function ({ diff, range, suggestion }) {\n  const pos = React.useContext(EnvPosContext)\n  const editorConnection = React.useContext(EditorContext)\n  const insStyle = {\n    style: { color: 'var(--vscode-textLink-foreground)' }\n  }\n  const delStyle = {\n    style: { color: 'var(--vscode-editorError-foreground)', textDecoration: 'line-through' }\n  }\n  const defStyle = {\n    style: { color: 'var(--vscode-editor-foreground)' }\n  }\n  function onClick() {\n    editorConnection.api.applyEdit({\n      changes: { [pos.uri]: [{ range, newText: suggestion }] }\n    })\n  }\n\n  const spans = diff.map (comp =>\n    comp.type === 'deletion' ? e('span', delStyle, comp.text) :\n    comp.type === 'insertion' ? e('span', insStyle, comp.text) :\n      e('span', defStyle, comp.text)\n  )\n  const fullDiff = e('span',\n    { onClick,\n      title: 'Apply suggestion',\n      className: 'link pointer dim font-code',\n      style: { display: 'inline-block', verticalAlign: 'text-top' } },\n    spans)\n  return fullDiff\n}");
        ctor(0, [v983_x_2.clone()], 8).u64(0, v983_x_1).finish()
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffString.spec_0._closed_0._boxed_const_1", module = "Lean.Meta.Hint")] pub c_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00_private_lean_meta_hint_0_lean_meta_hint_mkdiffstring_spec_0_closed_0_boxed_const_1 "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffString.spec_0._closed_0._boxed_const_1" = {
        let x_1 = 818u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffString.spec_1._closed_0._boxed_const_1", module = "Lean.Meta.Hint")] pub c_l_private_init_data_list_impl_0_list_flatmaptr_go_at_00_private_lean_meta_hint_0_lean_meta_hint_mkdiffstring_spec_1_closed_0_boxed_const_1 "_private.Init.Data.List.Impl.0.List.flatMapTR.go._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.mkDiffString.spec_1._closed_0._boxed_const_1" = {
        let x_1 = 821u32;
        boxed(x_1 as usize)
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("_private.Init.While.0.repeatM.erased._at_.Lean.Diff.diff._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.mkWhitespaceDiff.spec_1.spec_2._redArg._boxed_const_1", module = "Lean.Meta.Hint")] pub c_l_private_init_while_0_repeatm_erased_at_00lean_diff_diff_at_00_private_lean_meta_hint_0_lean_meta_hint_readablediff_mkwhitespacediff_spec_1_spec_2_redarg_boxed_const_1 "_private.Init.While.0.repeatM.erased._at_.Lean.Diff.diff._at_._private.Lean.Meta.Hint.0.Lean.Meta.Hint.readableDiff.mkWhitespaceDiff.spec_1.spec_2._redArg._boxed_const_1" = {
        let x_1 = 65u32;
        boxed(x_1 as usize)
    } }
}
