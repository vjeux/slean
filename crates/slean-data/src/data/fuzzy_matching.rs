//! Lean/Data/FuzzyMatching.lean: the fuzzy matcher of completion (LLVM's, after VS Code's), and
//! `String.charactersIn` (Lean/Server/Completion/CompletionUtils.lean), its first filter.
//!
//! Lean's code indexes strings by character count used as a byte position ("assuming all
//! characters are ASCII"); [`get`] reproduces `String.Pos.Raw.get` at such a position (the
//! character starting there, else the default `'A'`), so non-ASCII words score as in Lean.

use lean_obj::LString;
use lean_types::lean::data::fuzzy_matching::{CharRole, CharType};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};

type LOption<T> = lean_types::Option<T>;

/// `String.Pos.Raw.get s ⟨p⟩`.
fn get(s: &str, p: usize) -> char {
    if s.is_char_boundary(p) {
        s[p..].chars().next().unwrap_or('A')
    } else {
        'A'
    }
}
/// `Char.toLower`: ASCII letters only.
fn to_lower(c: char) -> char {
    if c.is_ascii_uppercase() {
        c.to_ascii_lowercase()
    } else {
        c
    }
}

/// `charType c`: ASCII alphanumerics are upper or lower, everything else a separator.
pub fn char_type(c: char) -> CharType {
    if c.is_ascii_alphanumeric() {
        if c.is_ascii_uppercase() {
            CharType::Upper
        } else {
            CharType::Lower
        }
    } else {
        CharType::Separator
    }
}
fn role(prev: Option<CharType>, curr: CharType, next: Option<CharType>) -> CharRole {
    if curr == CharType::Separator {
        CharRole::Separator
    } else if prev.is_none() || prev == Some(CharType::Separator) {
        CharRole::Head
    } else if curr == CharType::Lower {
        CharRole::Tail
    } else if prev == Some(CharType::Upper) && next != Some(CharType::Lower) {
        CharRole::Tail
    } else {
        CharRole::Head
    }
}
fn ty(c: char) -> CharType {
    char_type(c)
}
/// `stringInfo s`: each position's role from its neighbours (`iterateLookaround`).
fn string_info(s: &str) -> Vec<CharRole> {
    let len = s.chars().count();
    let f = |p: Option<char>, c: char, n: Option<char>| role(p.map(ty), ty(c), n.map(ty));
    match len {
        0 => vec![],
        1 => vec![f(None, get(s, 0), None)],
        _ => {
            let mut r = Vec::with_capacity(len);
            r.push(f(None, get(s, 0), Some(get(s, 1))));
            for i in 2..len {
                r.push(f(Some(get(s, i - 2)), get(s, i - 1), Some(get(s, i))));
            }
            r.push(f(Some(get(s, len - 2)), get(s, len - 1), None));
            r
        }
    }
}

const AWFUL: i16 = i16::MIN;

/// `Score.map`: an awful score stays.
fn map(x: i16, f: impl Fn(i16) -> i16) -> i16 {
    if x <= AWFUL { x } else { f(x) }
}

/// `fuzzyMatchCore`: the best score of a fuzzy match, by dynamic programming over the pattern
/// and word positions with a miss and a match score each (Int16 arithmetic, wrapping).
fn core(pattern: &str, word: &str, p_roles: &[CharRole], w_roles: &[CharRole]) -> Option<i64> {
    let plen = pattern.chars().count();
    let wlen = word.chars().count();
    let mut result = vec![AWFUL; plen * wlen * 2];
    let mut run_lengths = vec![0i16; plen * wlen];
    let mut start_penalties = vec![0i16; wlen];
    let mut last_sep_idx = 0usize;
    let mut penalty_ns: i16 = 0;
    let mut penalty_skip: i16 = 0;
    let role_at = |r: &[CharRole], i: usize| r.get(i).copied().unwrap_or(CharRole::Head);
    for w in 0..wlen {
        if w != 0 && role_at(w_roles, w) == CharRole::Separator {
            penalty_skip = 0;
            penalty_ns = penalty_ns.wrapping_add(1);
            last_sep_idx = w;
        }
        let skip = if w == 0 {
            3
        } else if role_at(w_roles, w) == CharRole::Head {
            1
        } else {
            0
        };
        penalty_skip = penalty_skip.wrapping_add(skip);
        start_penalties[w] = penalty_skip.wrapping_add(penalty_ns);
    }
    let didx = |p: usize, w: usize| p * wlen * 2 + w * 2;
    let idx = |p: usize, w: usize| p * wlen + w;
    let match_result = |p: usize, w: usize, pr: CharRole, wr: CharRole, consecutive: i16| {
        let mut score: i16 = 1;
        if get(pattern, p) == get(word, w) || (pr == CharRole::Head && wr == CharRole::Head) {
            score = score.wrapping_add(1);
        }
        if w == wlen.wrapping_sub(1) && p == plen.wrapping_sub(1) {
            score = score.wrapping_add(2);
        }
        if w == 0 {
            score = score.wrapping_add(3);
        }
        if consecutive > AWFUL {
            score = score.wrapping_add(consecutive);
        }
        score
    };
    for p in 0..plen {
        let end = wlen.saturating_sub(plen - p - 1);
        for w in p..end {
            let miss = if w >= 1 {
                result[didx(p, w - 1)].max(result[didx(p, w - 1) + 1])
            } else {
                AWFUL
            };
            let mut matched = AWFUL;
            let (pr, wr) = (role_at(p_roles, p), role_at(w_roles, w));
            let allow = to_lower(get(pattern, p)) == to_lower(get(word, w))
                && !(pr == CharRole::Head && wr != CharRole::Head);
            if allow {
                if p >= 1 {
                    let run = run_lengths[idx(p - 1, w - 1)].wrapping_add(1);
                    run_lengths[idx(p, w)] = run;
                    let from_miss = map(result[didx(p - 1, w - 1)], |x| {
                        x.wrapping_add(match_result(p, w, pr, wr, AWFUL))
                            .wrapping_sub(start_penalties[w])
                    });
                    let from_match = map(result[didx(p - 1, w - 1) + 1], |x| {
                        x.wrapping_add(match_result(p, w, pr, wr, run))
                    });
                    matched = map(from_miss.max(from_match), |s| {
                        if w >= last_sep_idx {
                            s.wrapping_add(1)
                        } else {
                            s
                        }
                    });
                } else {
                    run_lengths[idx(p, w)] = 1;
                    matched = match_result(p, w, pr, wr, AWFUL).wrapping_sub(start_penalties[w]);
                }
            }
            let d = didx(p, w);
            result[d] = miss;
            result[d + 1] = matched;
        }
    }
    let d = didx(plen - 1, wlen - 1);
    let best = result[d].max(result[d + 1]);
    (best > AWFUL).then_some(best as i64)
}

/// `String.charactersIn a b`: `a`'s characters occur in `b` in order, compared by
/// `Char.toLower`.
pub fn characters_in(a: &LString, b: &LString) -> bool {
    let mut a = a.as_str().chars().peekable();
    for bc in b.as_str().chars() {
        match a.peek() {
            None => return true,
            Some(&ac) if to_lower(ac) == to_lower(bc) => {
                a.next();
            }
            Some(_) => {}
        }
    }
    a.peek().is_none()
}

fn score(pattern: &LString, word: &LString) -> Option<f64> {
    let (ps, ws) = (pattern.as_str(), word.as_str());
    if ps.is_empty() {
        return Some(1.0);
    }
    let (plen, wlen) = (ps.chars().count(), ws.chars().count());
    if plen > wlen || !characters_in(pattern, word) {
        return None;
    }
    let mut s = core(ps, ws, &string_info(ps), &string_info(ws))?;
    if plen == wlen {
        s *= 2;
    }
    let plen = plen as i64;
    let perfect_match = 4 * plen + (plen * (plen + 1) / 2 - 1);
    let norm = s as f64 / perfect_match as f64;
    // `min 1 (max 0 norm)`, Float's `maxOfLe`/`minOfLe`.
    let m = if 0.0 <= norm { norm } else { 0.0 };
    Some(if 1.0 <= m { 1.0 } else { m })
}

/// `fuzzyMatchScore? pattern word`: a score in `[0, 1]`, or `none` without a match.
pub fn fuzzy_match_score_q(pattern: &LString, word: &LString) -> LOption<Boxed<f64>> {
    LOption::from_option(score(pattern, word).map(Boxed::new))
}
/// `fuzzyMatchScoreWithThreshold? pattern word threshold`.
pub fn fuzzy_match_score_with_threshold_q(
    pattern: &LString,
    word: &LString,
    threshold: f64,
) -> LOption<Boxed<f64>> {
    LOption::from_option(
        score(pattern, word)
            .filter(|&s| s > threshold)
            .map(Boxed::new),
    )
}
/// `fuzzyMatch pattern word threshold`.
pub fn fuzzy_match(pattern: &LString, word: &LString, threshold: f64) -> bool {
    score(pattern, word).is_some_and(|s| s > threshold)
}
