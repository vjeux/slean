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
fn iterate_lookaround<A>(
    f: impl Fn(Option<char>, char, Option<char>) -> A,
    string: &str,
) -> Vec<A> {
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
        result.push(f(
            Some(get(string, i - 2)),
            get(string, i - 1),
            Some(get(string, i)),
        ));
    }
    result.push(f(Some(get(string, len - 2)), get(string, len - 1), None));
    result
}

/// `Lean.FuzzyMatching.iterateLookaround f string` (its C entry): `f` a Lean closure.
#[lean_obj::lean_export("_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.iterateLookaround", erased = [0], red_arg(x1, x2))]
pub fn iterate_lookaround_entry(f: Obj, string: LString) -> LArray<Obj> {
    let f = lean_obj::closure::Closure::from_obj(f);
    let opt = |c: Option<char>| match c {
        Some(c) => LOption::some(Boxed::new(c as u32)).into_obj(),
        None => LOption::<Boxed<u32>>::none().into_obj(),
    };
    LArray::from_vec(iterate_lookaround(
        |p, c, n| {
            f.clone()
                .into_apply3(opt(p), Boxed::new(c as u32).into_obj(), opt(n))
        },
        string.as_str(),
    ))
}

/// `containsInOrderLower a b`: `a`'s characters occur in `b` in order, compared by
/// `Char.toLower`.
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.containsInOrderLower",
    boxed
)]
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
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.containsInOrderLower.go",
    boxed
)]
pub fn contains_in_order_lower_go_entry(
    a: &LString,
    b: &LString,
    a_pos: lean_types::init::prelude::PosRaw,
    b_pos: lean_types::init::prelude::PosRaw,
) -> bool {
    use lean_types::init::prelude::PosRawApi as _;
    let pos = |p: &lean_types::init::prelude::PosRaw| {
        p.byte_idx().to_u64().map_or(usize::MAX, |n| n as usize)
    };
    contains_in_order_lower_go(a.as_str(), b.as_str(), pos(&a_pos), pos(&b_pos))
}

/// `charType c`: ASCII alphanumerics are upper or lower, everything else a separator.
#[lean_obj::lean_export("Lean.FuzzyMatching.charType", boxed, ret_repr = u8)]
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
#[lean_obj::lean_export("Lean.FuzzyMatching.charRole", boxed, repr(x1 = u8), ret_repr = u8)]
pub fn char_role_entry(
    prev: &LOption<Boxed<CharType>>,
    curr: CharType,
    next: &LOption<Boxed<CharType>>,
) -> CharRole {
    char_role(
        prev.get().map(|t| t.get()),
        curr,
        next.get().map(|t| t.get()),
    )
}

/// The characters `String.Pos.Raw.get s ⟨i⟩` reads at the first `len` character-count
/// positions (`len` is `s.length`): the bytes themselves when `s` is ASCII.
fn index_chars(s: &str, len: usize) -> Vec<char> {
    if s.len() == len {
        s.bytes().map(char::from).collect()
    } else {
        (0..len).map(|i| get(s, i)).collect()
    }
}

/// `stringInfo s`: each position's role from its neighbours.
fn string_info(s: &str) -> Vec<CharRole> {
    string_info_chars(&index_chars(s, s.chars().count()))
}

/// `stringInfo` over the characters [`index_chars`] read (`iterateLookaround`'s positions).
fn string_info_chars(cs: &[char]) -> Vec<CharRole> {
    let ty: Vec<CharType> = cs.iter().map(|&c| char_type(c)).collect();
    let len = ty.len();
    match len {
        0 => Vec::new(),
        1 => vec![char_role(None, ty[0], None)],
        _ => {
            let mut result = Vec::with_capacity(len);
            result.push(char_role(None, ty[0], Some(ty[1])));
            for i in 2..len {
                result.push(char_role(Some(ty[i - 2]), ty[i - 1], Some(ty[i])));
            }
            result.push(char_role(Some(ty[len - 2]), ty[len - 1], None));
            result
        }
    }
}

/// `stringInfo s` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.stringInfo",
    boxed
)]
pub fn string_info_entry(s: &LString) -> LArray<Boxed<CharRole>> {
    LArray::from_vec(
        string_info(s.as_str())
            .into_iter()
            .map(Boxed::new)
            .collect(),
    )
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
    let msg = slean_init::system::init::util::mk_panic_message_with_decl(
        &LString::new("Lean.Data.FuzzyMatching"),
        &LString::new("_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.ofInt16!"),
        Nat::small(127),
        Nat::small(2),
        &LString::new("assertion violation: x != awful.inner\n  "),
    );
    // `instInhabitedScore`: `⟨0⟩`.
    let default: lean_types::init::prelude::Inhabited<Boxed<u16>> =
        Value::from_obj(Boxed::new(0u16).into_obj());
    lean_types::externs::init::prelude::panic_core(&default, msg).get() as i16
}

/// `selectBest missScore matchScore`.
fn select_best(miss_score: i16, match_score: i16) -> i16 {
    miss_score.max(match_score)
}

/// `Score.awful` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.awful",
    module = "Lean.Data.FuzzyMatching"
)]
pub fn score_awful_entry() -> u16 {
    score_awful() as u16
}

/// `Score.isAwful x` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.isAwful",
    boxed
)]
pub fn score_is_awful_entry(x: u16) -> bool {
    score_is_awful(x as i16)
}

/// `Score.map x f` (its C entry): `f` a Lean closure on `Int16`.
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.map",
    boxed
)]
pub fn score_map_entry(x: u16, f: Obj) -> u16 {
    let f = lean_obj::closure::Closure::from_obj(f);
    score_map(x as i16, |y| {
        Boxed::<u16>::from_obj(f.into_apply1(Boxed::new(y as u16).into_obj())).get() as i16
    }) as u16
}

/// `Score.toInt16? x` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.toInt16?",
    boxed
)]
pub fn score_to_int16_q_entry(x: u16) -> LOption<Boxed<u16>> {
    LOption::from_option(score_to_int16_q(x as i16).map(|y| Boxed::new(y as u16)))
}

/// `Score.toInt? x` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.toInt?",
    boxed
)]
pub fn score_to_int_q_entry(x: u16) -> LOption<Int> {
    LOption::from_option(score_to_int_q(x as i16).map(Int::from_i64))
}

/// `Score.ofInt16! x` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.Score.ofInt16!",
    boxed
)]
pub fn score_of_int16_bang_entry(x: u16) -> u16 {
    score_of_int16_bang(x as i16) as u16
}

/// `selectBest missScore matchScore` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.selectBest",
    boxed
)]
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
fn allow_match(
    pattern_char: char,
    word_char: char,
    pattern_role: CharRole,
    word_role: CharRole,
) -> bool {
    if to_lower(pattern_char) != to_lower(word_char) {
        return false;
    }
    !(pattern_role == CharRole::Head && word_role != CharRole::Head)
}

/// `fuzzyMatchCore`: the best score of a fuzzy match, by dynamic programming over the pattern
/// and word positions with a miss and a match score each (`Int16` arithmetic, wrapping).
fn fuzzy_match_core(
    pattern: &str,
    word: &str,
    pattern_roles: &[CharRole],
    word_roles: &[CharRole],
) -> Option<i64> {
    let pc = index_chars(pattern, pattern.chars().count());
    let wc = index_chars(word, word.chars().count());
    fuzzy_match_core_chars(&pc, &wc, pattern_roles, word_roles)
}

thread_local! {
    /// `fuzzyMatchCore`'s tables (`result`, `runLengths`, `startPenalties`), reused across calls.
    static TABLES: std::cell::RefCell<(Vec<i16>, Vec<i16>, Vec<i16>)> =
        const { std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
}

/// `fuzzyMatchCore` over the characters [`index_chars`] reads (`String.Pos.Raw.get pattern ⟨i⟩` is
/// `pattern[i]`), the lowercase ones precomputed for `allowMatch`.
fn fuzzy_match_core_chars(
    pattern: &[char],
    word: &[char],
    pattern_roles: &[CharRole],
    word_roles: &[CharRole],
) -> Option<i64> {
    TABLES.with(|t| {
        let mut t = t.borrow_mut();
        let (result, run_lengths, start_penalties) = &mut *t;
        fuzzy_match_core_in(
            pattern,
            word,
            pattern_roles,
            word_roles,
            result,
            run_lengths,
            start_penalties,
        )
    })
}

/// `fuzzyMatchCore`'s dynamic program, in the given tables.
fn fuzzy_match_core_in(
    pattern: &[char],
    word: &[char],
    pattern_roles: &[CharRole],
    word_roles: &[CharRole],
    result: &mut Vec<i16>,
    run_lengths: &mut Vec<i16>,
    start_penalties: &mut Vec<i16>,
) -> Option<i64> {
    let plen = pattern.len();
    let wlen = word.len();
    let pattern_lower: Vec<char> = pattern.iter().map(|&c| to_lower(c)).collect();
    let word_lower: Vec<char> = word.iter().map(|&c| to_lower(c)).collect();
    // `xs[i]!` on the role arrays (`stringInfo` has one role per character).
    let role_at = |r: &[CharRole], i: usize| {
        let past = || crate::compiler_ir::array_get_bang_out_of_bounds(CharRole::Head);
        r.get(i).copied().unwrap_or_else(past)
    };
    let get_double_idx = |p: usize, w: usize| p * wlen * 2 + w * 2;
    let get_idx = |p: usize, w: usize| p * wlen + w;
    let match_result =
        |p: usize, w: usize, pattern_role: CharRole, word_role: CharRole, consecutive: i16| {
            let mut score: i16 = 1;
            if pattern[p] == word[w]
                || (pattern_role == CharRole::Head && word_role == CharRole::Head)
            {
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
    result.clear();
    result.resize(plen * wlen * 2, score_awful());
    run_lengths.clear();
    run_lengths.resize(plen * wlen, 0);
    start_penalties.clear();
    start_penalties.resize(wlen, 0);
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
            // `allowMatch pattern[p] word[w] patternRole wordRole`, on the lowercase characters.
            if allow_match(pattern_lower[p], word_lower[w], pattern_role, word_role) {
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
                        if w >= last_sep_idx {
                            score.wrapping_add(1)
                        } else {
                            score
                        }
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
    let d = get_double_idx(plen.saturating_sub(1), wlen.saturating_sub(1));
    // (`result[i]!`: nothing in the table of an empty pattern or word)
    let score = |i: usize| crate::data::panic::elem(result, i, || 0);
    score_to_int_q(select_best(score(d), score(d + 1)))
}

/// `fuzzyMatchCore pattern word patternRoles wordRoles` (its C entry).
#[lean_obj::lean_export(
    "_private.Lean.Data.FuzzyMatching.0.Lean.FuzzyMatching.fuzzyMatchCore",
    boxed
)]
pub fn fuzzy_match_core_entry(
    pattern: &LString,
    word: &LString,
    pattern_roles: &LArray<Boxed<CharRole>>,
    word_roles: &LArray<Boxed<CharRole>>,
) -> LOption<Int> {
    let roles = |a: &LArray<Boxed<CharRole>>| a.iter().map(|r| r.get()).collect::<Vec<_>>();
    LOption::from_option(
        fuzzy_match_core(
            pattern.as_str(),
            word.as_str(),
            &roles(pattern_roles),
            &roles(word_roles),
        )
        .map(Int::from_i64),
    )
}

/// `String.charactersIn a b`: `a`'s characters occur in `b` in order, compared by
/// `Char.toLower`.
pub fn characters_in(a: &LString, b: &LString) -> bool {
    let (a, b) = (a.as_str(), b.as_str());
    // An ASCII pattern: no byte of a multi-byte character equals an ASCII one, and `Char.toLower`
    // maps only ASCII letters, so comparing bytes is comparing characters.
    if a.is_ascii() {
        let mut a = a.bytes().peekable();
        for bc in b.bytes() {
            match a.peek() {
                None => return true,
                Some(&ac) if ac.to_ascii_lowercase() == bc.to_ascii_lowercase() => {
                    a.next();
                }
                Some(_) => {}
            }
        }
        return a.peek().is_none();
    }
    let mut a = a.chars().peekable();
    for bc in b.chars() {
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
    let (pc, wc) = (index_chars(ps, plen), index_chars(ws, wlen));
    let mut s = fuzzy_match_core_chars(&pc, &wc, &string_info_chars(&pc), &string_info_chars(&wc))?;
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
#[lean_obj::lean_export("Lean.FuzzyMatching.fuzzyMatchScore?", boxed)]
pub fn fuzzy_match_score_q(pattern: &LString, word: &LString) -> LOption<Boxed<f64>> {
    LOption::from_option(score(pattern, word).map(Boxed::new))
}

/// `fuzzyMatchScoreWithThreshold? pattern word threshold`.
#[lean_obj::lean_export("Lean.FuzzyMatching.fuzzyMatchScoreWithThreshold?", boxed)]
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
#[lean_obj::lean_export("Lean.FuzzyMatching.fuzzyMatch", boxed)]
pub fn fuzzy_match(pattern: &LString, word: &LString, threshold: f64) -> bool {
    score(pattern, word).is_some_and(|s| s > threshold)
}

/// `fuzzyMatchScore?._closed_3._boxed_const_1` (src/Lean/Data/FuzzyMatching.lean): `Float.ofNat 1`
/// boxed, a closed constant of the module's initializer.
#[lean_obj::lean_export(
    "Lean.FuzzyMatching.fuzzyMatchScore?._closed_3._boxed_const_1",
    module = "Lean.Data.FuzzyMatching"
)]
pub fn fuzzy_match_score_q_boxed_const_1() -> lean_obj::Obj {
    use lean_types::containers::BoxedApi as _;
    lean_obj::Value::into_obj(lean_types::Boxed::<f64>::new(1.0))
}

/// The compiled code of this module's derived instances that no derive writes (spec 002 FR17).
#[path = "fuzzy_matching/derived.rs"]
pub mod derived;
