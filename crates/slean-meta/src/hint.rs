//! Port of Lean v4.36.0's `src/Lean/Meta/Hint.lean` (Copyright Lean FRO, Apache 2.0) on
//! SAFETY.md's safe API, first part: the inline diffs of suggestions (`readableDiff` and its
//! helpers, `mkDiffString`). `Diff.diff` is Lean's compiled specialization (for words and for
//! characters, imported below). The suggestion widgets and `MessageData.hint` stay compiled.

#![forbid(unsafe_code)]

use lean_obj::{LArray, LString, Obj, Value};
use lean_types::lean::util::diff::Action;
use lean_types::{Boxed, Prod};
#[allow(unused_imports)]
use slean_core::rt::views::*;

type Edit = Prod<Boxed<Action>, LString>;

lean_obj::import! {
    /// `Diff.diff` on `Array String` (`readableDiff.wordDiff`'s specialization).
    fn diff_words(original: LArray<LString>, edited: LArray<LString>) -> LArray<Prod<Boxed<Action>, LString>> = "l_Lean_Diff_diff___at___00__private_Lean_Meta_Hint_0__Lean_Meta_Hint_readableDiff_wordDiff_spec__1";
    /// `Diff.diff` on `Array Char` (`readableDiff.mkWhitespaceDiff`'s specialization, which
    /// `charDiff` shares).
    fn diff_chars(original: LArray<Boxed<u32>>, edited: LArray<Boxed<u32>>) -> LArray<Prod<Boxed<Action>, Boxed<u32>>> = "l_Lean_Diff_diff___at___00__private_Lean_Meta_Hint_0__Lean_Meta_Hint_readableDiff_mkWhitespaceDiff_spec__1";
}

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
    diff_chars(chars_of(s), chars_of(t))
        .iter()
        .map(|p| {
            (
                action_of(p.fst()),
                char::from_u32(p.snd().get()).unwrap_or('A'),
            )
        })
        .collect()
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
        None => lean_calls::init::prelude::panic_core(
            &lean_types::init::prelude::Inhabited::mk(LString::new("")),
            LString::new("Error: index out of bounds"),
        )
        .as_str()
        .to_string(),
    }
}

/// `readableDiff.wordDiff s s'`.
fn word_diff(s: &str, t: &str) -> Vec<(Action, String)> {
    let (words, wss) = split_words(s);
    let (words2, wss2) = split_words(t);
    let diff: Vec<(Action, String)> = diff_words(
        LArray::from_vec(words.iter().map(|w| LString::new(w)).collect()),
        LArray::from_vec(words2.iter().map(|w| LString::new(w)).collect()),
    )
    .iter()
    .map(|p| (action_of(p.fst()), p.snd().as_str().to_string()))
    .collect();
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

/// The compiled entries.
pub mod exports {
    use super::*;

    pub fn readable_diff(s: LString, t: LString, granularity: u8) -> LArray<Edit> {
        to_lean(super::readable_diff(s.as_str(), t.as_str(), granularity))
    }
    pub fn mk_diff_string(ds: LArray<Edit>) -> LString {
        LString::new(&super::mk_diff_string(&of_lean(&ds)))
    }
    pub fn split_words(s: &LString) -> Prod<LArray<LString>, LArray<LString>> {
        let (w, ws) = super::split_words(s.as_str());
        Prod::new(
            LArray::from_vec(w.iter().map(|x| LString::new(x)).collect()),
            LArray::from_vec(ws.iter().map(|x| LString::new(x)).collect()),
        )
    }
    pub fn mk_whitespace_diff(old_ws: LString, new_ws: LString) -> LArray<Edit> {
        to_lean(super::mk_whitespace_diff(old_ws.as_str(), new_ws.as_str()))
    }
    pub fn word_diff(s: &LString, t: &LString) -> LArray<Edit> {
        to_lean(super::word_diff(s.as_str(), t.as_str()))
    }
    pub fn char_diff(s: LString, t: LString) -> LArray<Edit> {
        to_lean(join_char_diff(&char_diff_raw(s.as_str(), t.as_str())))
    }
}

#[allow(dead_code)]
fn _unused(_: Obj) -> Option<LArray<Obj>> {
    None.map(Value::from_obj)
}
