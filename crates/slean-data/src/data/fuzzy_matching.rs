//! Port of `Lean.Data.FuzzyMatching` (`src/Lean/Data/FuzzyMatching.lean`): the fuzzy matcher of
//! completion (LLVM's, after VS Code's). `String.charactersIn` (Lean/Server/Completion/
//! CompletionUtils.lean), its first filter, is here too.
//!
//! Lean's code indexes strings by character count used as a byte position ("assuming all
//! characters are ASCII"); [`get`] reproduces `String.Pos.Raw.get` at such a position (the
//! character starting there, else the default `'A'`), so non-ASCII words score as in Lean.
//!
//! A `Score` is its `Int16` (`awful`, the minimum, standing for -∞); the hot path runs on Rust
//! values, and each definition's C entry wraps the Rust function of the same name.

use lean_obj::{Int, LArray, LString, Nat, Obj, Value};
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

/// `iterateLookaround f string`: `f` at each position with its neighbours (positions as
/// character counts).
fn iterate_lookaround<A>(f: impl Fn(Option<char>, char, Option<char>) -> A, string: &str) -> Vec<A> {
    if string.is_empty() {
        return Vec::new();
    }
    let len = string.chars().count();
    if len == 1 {
        return vec![f(None, get(string, 0), None)];
    }
    let mut result = Vec::with_capacity(len);
    result.push(f(None, get(string, 0), Some(get(string, 1))));
    for i in 2..len {
        result.push(f(Some(get(string, i - 2)), get(string, i - 1), Some(get(string, i))));
    }
    result.push(f(Some(get(string, len - 2)), get(string, len - 1), None));
    result
}

/// `Lean.FuzzyMatching.iterateLookaround f string` (its C entry): `f` a Lean closure.
pub fn iterate_lookaround_entry(f: Obj, string: LString) -> LArray<Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    let opt = |c: Option<char>| match c {
        Some(c) => LOption::some(Boxed::new(c as u32)).into_obj(),
        None => LOption::<Boxed<u32>>::none().into_obj(),
    };
    LArray::from_vec(iterate_lookaround(
        |p, c, n| f.apply3(opt(p), Boxed::new(c as u32).into_obj(), opt(n)),
        string.as_str(),
    ))
}

/// `containsInOrderLower a b`: `a`'s characters occur in `b` in order, compared by
/// `Char.toLower`.
pub fn contains_in_order_lower(a: &LString, b: &LString) -> bool {
    contains_in_order_lower_go(a.as_str(), b.as_str(), 0, 0)
}

/// `containsInOrderLower.go aPos bPos` (byte positions).
fn contains_in_order_lower_go(a: &str, b: &str, mut a_pos: usize, mut b_pos: usize) -> bool {
    loop {
        if a_pos >= a.len() {
            return true;
        }
        if b_pos >= b.len() {
            return false;
        }
        let ac = get(a, a_pos);
        let bc = get(b, b_pos);
        b_pos += bc.len_utf8();
        if to_lower(ac) == to_lower(bc) {
            a_pos += ac.len_utf8();
        }
    }
}

/// `containsInOrderLower.go a b aPos bPos` (its C entry).
pub fn contains_in_order_lower_go_entry(
    a: &LString,
    b: &LString,
    a_pos: lean_types::init::prelude::PosRaw,
    b_pos: lean_types::init::prelude::PosRaw,
) -> bool {
    use lean_types::init::prelude::PosRawApi as _;
    let pos = |p: &lean_types::init::prelude::PosRaw| p.byte_idx().to_u64().map_or(usize::MAX, |n| n as usize);
    contains_in_order_lower_go(a.as_str(), b.as_str(), pos(&a_pos), pos(&b_pos))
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

/// `charRole prev? curr next?`.
fn char_role(prev: Option<CharType>, curr: CharType, next: Option<CharType>) -> CharRole {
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

/// `Lean.FuzzyMatching.charRole prev? curr next?` (its C entry).
pub fn char_role_entry(
    prev: &LOption<Boxed<CharType>>,
    curr: CharType,
    next: &LOption<Boxed<CharType>>,
) -> CharRole {
    char_role(prev.get().map(|t| t.get()), curr, next.get().map(|t| t.get()))
}

/// `stringInfo s`: each position's role from its neighbours.
fn string_info(s: &str) -> Vec<CharRole> {
    iterate_lookaround(
        |prev, curr, next| char_role(prev.map(char_type), char_type(curr), next.map(char_type)),
        s,
    )
}

/// `stringInfo s` (its C entry).
pub fn string_info_entry(s: &LString) -> LArray<Boxed<CharRole>> {
    LArray::from_vec(string_info(s.as_str()).into_iter().map(Boxed::new).collect())
}

/// `Score.awful`: `⟨Int16.minValue⟩`.
pub fn score_awful() -> i16 {
    i16::MIN
}

/// `Score.isAwful x`.
fn score_is_awful(x: i16) -> bool {
    x <= score_awful()
}

/// `Score.map x f`: an awful score stays.
fn score_map(x: i16, f: impl FnOnce(i16) -> i16) -> i16 {
    if score_is_awful(x) { x } else { f(x) }
}

/// `Score.toInt16? x`.
fn score_to_int16_q(x: i16) -> Option<i16> {
    if score_is_awful(x) { None } else { Some(x) }
}

/// `Score.toInt? x`.
fn score_to_int_q(x: i16) -> Option<i64> {
    score_to_int16_q(x).map(i64::from)
}

/// `Score.ofInt16! x`: `assert! x != awful.inner`, a panic (and `default`) otherwise.
fn score_of_int16_bang(x: i16) -> i16 {
    if x != score_awful() {
        return x;
    }
    let msg = lean_calls::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Data.FuzzyMatching"),
        &LString::new("_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.ofInt16!"),
        Nat::small(127),
        Nat::small(2),
        &LString::new("assertion violation: x != awful.inner\n  "),
    );
    // `instInhabitedScore`: `⟨0⟩`.
    let default: lean_types::init::prelude::Inhabited<Boxed<u16>> =
        Value::from_obj(Boxed::new(0u16).into_obj());
    lean_calls::init::prelude::panic_core(&default, msg).get() as i16
}

/// `selectBest missScore matchScore`.
fn select_best(miss_score: i16, match_score: i16) -> i16 {
    miss_score.max(match_score)
}

/// `Score.awful` (its C entry).
pub fn score_awful_entry() -> u16 {
    score_awful() as u16
}

/// `Score.isAwful x` (its C entry).
pub fn score_is_awful_entry(x: u16) -> bool {
    score_is_awful(x as i16)
}

/// `Score.map x f` (its C entry): `f` a Lean closure on `Int16`.
pub fn score_map_entry(x: u16, f: Obj) -> u16 {
    let f = lean_obj::closure::Closure::from_obj(f);
    score_map(x as i16, |y| {
        Boxed::<u16>::from_obj(f.apply1(Boxed::new(y as u16).into_obj())).get() as i16
    }) as u16
}

/// `Score.toInt16? x` (its C entry).
pub fn score_to_int16_q_entry(x: u16) -> LOption<Boxed<u16>> {
    LOption::from_option(score_to_int16_q(x as i16).map(|y| Boxed::new(y as u16)))
}

/// `Score.toInt? x` (its C entry).
pub fn score_to_int_q_entry(x: u16) -> LOption<Int> {
    LOption::from_option(score_to_int_q(x as i16).map(Int::from_i64))
}

/// `Score.ofInt16! x` (its C entry).
pub fn score_of_int16_bang_entry(x: u16) -> u16 {
    score_of_int16_bang(x as i16) as u16
}

/// `selectBest missScore matchScore` (its C entry).
pub fn select_best_entry(miss_score: u16, match_score: u16) -> u16 {
    select_best(miss_score as i16, match_score as i16) as u16
}

/// `fuzzyMatchCore.skipPenalty wordRole wordStart`.
fn skip_penalty(word_role: CharRole, word_start: bool) -> i16 {
    if word_start {
        return 3;
    }
    if word_role == CharRole::Head {
        return 1;
    }
    0
}

/// `fuzzyMatchCore.allowMatch patternChar wordChar patternRole wordRole`.
fn allow_match(pattern_char: char, word_char: char, pattern_role: CharRole, word_role: CharRole) -> bool {
    if to_lower(pattern_char) != to_lower(word_char) {
        return false;
    }
    !(pattern_role == CharRole::Head && word_role != CharRole::Head)
}

/// `fuzzyMatchCore`: the best score of a fuzzy match, by dynamic programming over the pattern
/// and word positions with a miss and a match score each (`Int16` arithmetic, wrapping).
fn fuzzy_match_core(pattern: &str, word: &str, pattern_roles: &[CharRole], word_roles: &[CharRole]) -> Option<i64> {
    let plen = pattern.chars().count();
    let wlen = word.chars().count();
    // `xs[i]!` on the role arrays (always in bounds: `stringInfo` has one role per character).
    let role_at = |r: &[CharRole], i: usize| r.get(i).copied().unwrap_or(CharRole::Head);
    let get_double_idx = |p: usize, w: usize| p * wlen * 2 + w * 2;
    let get_idx = |p: usize, w: usize| p * wlen + w;
    let match_result = |p: usize, w: usize, pattern_role: CharRole, word_role: CharRole, consecutive: i16| {
        let mut score: i16 = 1;
        if get(pattern, p) == get(word, w) || (pattern_role == CharRole::Head && word_role == CharRole::Head) {
            score = score.wrapping_add(1);
        }
        if w == wlen.wrapping_sub(1) && p == plen.wrapping_sub(1) {
            score = score.wrapping_add(2);
        }
        if w == 0 {
            score = score.wrapping_add(3);
        }
        if let Some(bonus) = score_to_int16_q(consecutive) {
            score = score.wrapping_add(bonus);
        }
        score
    };
    let mut result = vec![score_awful(); plen * wlen * 2];
    let mut run_lengths = vec![0i16; plen * wlen];
    let mut start_penalties = vec![0i16; wlen];
    let mut last_sep_idx = 0usize;
    let mut penalty_ns: i16 = 0;
    let mut penalty_skip: i16 = 0;
    for w in 0..wlen {
        if w != 0 && role_at(word_roles, w) == CharRole::Separator {
            penalty_skip = 0;
            penalty_ns = penalty_ns.wrapping_add(1);
            last_sep_idx = w;
        }
        penalty_skip = penalty_skip.wrapping_add(skip_penalty(role_at(word_roles, w), w == 0));
        start_penalties[w] = penalty_skip.wrapping_add(penalty_ns);
    }
    for p in 0..plen {
        let end = wlen.saturating_sub(plen - p - 1);
        for w in p..end {
            // `getMiss`/`getMatch` read `result[getDoubleIdx p w]` and the cell after it.
            let miss_score = if w >= 1 {
                let d = get_double_idx(p, w - 1);
                select_best(result[d], result[d + 1])
            } else {
                score_awful()
            };
            let mut match_score = score_awful();
            let (pattern_role, word_role) = (role_at(pattern_roles, p), role_at(word_roles, w));
            if allow_match(get(pattern, p), get(word, w), pattern_role, word_role) {
                if p >= 1 {
                    let run_length = run_lengths[get_idx(p - 1, w - 1)].wrapping_add(1);
                    run_lengths[get_idx(p, w)] = run_length;
                    let d = get_double_idx(p - 1, w - 1);
                    let from_miss = score_map(result[d], |x| {
                        x.wrapping_add(match_result(p, w, pattern_role, word_role, score_awful()))
                            .wrapping_sub(start_penalties[w])
                    });
                    let from_match = score_map(result[d + 1], |x| {
                        x.wrapping_add(match_result(
                            p,
                            w,
                            pattern_role,
                            word_role,
                            score_of_int16_bang(run_length),
                        ))
                    });
                    // The main identifier bonus.
                    match_score = score_map(select_best(from_miss, from_match), |score| {
                        if w >= last_sep_idx { score.wrapping_add(1) } else { score }
                    });
                } else {
                    run_lengths[get_idx(p, w)] = 1;
                    match_score = score_of_int16_bang(
                        match_result(p, w, pattern_role, word_role, score_awful())
                            .wrapping_sub(start_penalties[w]),
                    );
                }
            }
            // `set result p w missScore matchScore`.
            let d = get_double_idx(p, w);
            result[d] = miss_score;
            result[d + 1] = match_score;
        }
    }
    let d = get_double_idx(plen - 1, wlen - 1);
    score_to_int_q(select_best(result[d], result[d + 1]))
}

/// `fuzzyMatchCore pattern word patternRoles wordRoles` (its C entry).
pub fn fuzzy_match_core_entry(
    pattern: &LString,
    word: &LString,
    pattern_roles: &LArray<Boxed<CharRole>>,
    word_roles: &LArray<Boxed<CharRole>>,
) -> LOption<Int> {
    let roles = |a: &LArray<Boxed<CharRole>>| a.iter().map(|r| r.get()).collect::<Vec<_>>();
    LOption::from_option(
        fuzzy_match_core(pattern.as_str(), word.as_str(), &roles(pattern_roles), &roles(word_roles))
            .map(Int::from_i64),
    )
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

/// `fuzzyMatchScore? pattern word`, on Rust values.
fn score(pattern: &LString, word: &LString) -> Option<f64> {
    let (ps, ws) = (pattern.as_str(), word.as_str());
    if ps.is_empty() {
        return Some(1.0);
    }
    let (plen, wlen) = (ps.chars().count(), ws.chars().count());
    if plen > wlen || !characters_in(pattern, word) {
        return None;
    }
    let mut s = fuzzy_match_core(ps, ws, &string_info(ps), &string_info(ws))?;
    // Bonus if every character is matched.
    if plen == wlen {
        s *= 2;
    }
    // The perfect score per character, and for a full match given `matchResult`'s heuristic
    // (the latter term the bonus of a perfect consecutive run).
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
