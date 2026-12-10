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
pub fn widget_contains(query: LString, text: LString) -> bool {
    !kmp_search(query, text).is_empty()
}

/// `Lean.Widget.matchEndPos query startPos`: `startPos + query`.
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
        let m = lean_calls::init::data::string::basic::raw_extract(
            &text,
            &pos(match_pos),
            &pos(match_end),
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
    lean_calls::init::prelude::panic_core::<PosRaw>(
        &lean_types::init::prelude::Inhabited::from_obj(pos(0).into_obj()),
        msg,
    )
}

/// `highlightStringMatches?.nonMatch? p matchPosition`: the text between, if any.
pub fn highlight_string_matches_q_non_match_q(
    text: &LString,
    p: &PosRaw,
    match_position: &PosRaw,
) -> LOption<TaggedText<Obj>> {
    if p.byte_idx() >= match_position.byte_idx() {
        return LOption::none();
    }
    let non_match = lean_calls::init::data::string::basic::raw_extract(text, p, match_position);
    LOption::some(TaggedText::text(non_match))
}

/// `advanceTaggedTextHighlightState.updateMatches query ms p`: the matches ending after `p`
/// (the array holds them last-first).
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
pub fn advance_tagged_text_highlight_state(
    text: LString,
    highlighted: Obj,
    s: TaggedTextHighlightState,
) -> Obj {
    let query = s.query().clone();
    let p = s.p().clone();
    let ms = s.ms().clone();
    let n = ms.len();
    let map_idx = Closure::from_fn(1, move |a| {
        let i = Nat::from_obj(crate::support::arg1(a));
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
