//! Port of the string helpers of Lean v4.36.0's `src/Lean/DocString/Markdown.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0): escaping, code fences, line prefixes and joins used to render docstrings
//! as Markdown. The `ToMarkdown` instances, generic over the inline and block extensions, stay
//! compiled (specialized at their call sites).

#![forbid(unsafe_code)]

/// `trimEndSpaces s`.
pub fn trim_end_spaces(s: &str) -> String {
    s.trim_end_matches(' ').to_owned()
}

/// `prefixLines p lines`.
pub fn prefix_lines(p: &str, lines: &[String]) -> Vec<String> {
    let p_trim = trim_end_spaces(p);
    lines
        .iter()
        .map(|l| {
            if l.is_empty() {
                p_trim.clone()
            } else {
                format!("{p}{l}")
            }
        })
        .collect()
}

/// `prefixListLines head rest lines`.
pub fn prefix_list_lines(head: &str, rest: &str, lines: &[String]) -> Vec<String> {
    let (head_trim, rest_trim) = (trim_end_spaces(head), trim_end_spaces(rest));
    lines
        .iter()
        .enumerate()
        .map(|(i, l)| {
            let (p, p_trim) = if i == 0 {
                (head, &head_trim)
            } else {
                (rest, &rest_trim)
            };
            if l.is_empty() {
                p_trim.clone()
            } else {
                format!("{p}{l}")
            }
        })
        .collect()
}

/// `joinBlocks blocks`: non-empty blocks separated by an empty line.
pub fn join_blocks(blocks: &[Vec<String>]) -> Vec<String> {
    let mut acc: Vec<String> = Vec::new();
    for b in blocks {
        if b.is_empty() {
            continue;
        }
        if acc.is_empty() {
            acc = b.clone();
        } else {
            acc.push(String::new());
            acc.extend(b.iter().cloned());
        }
    }
    acc
}

/// `glueInlineBoundary l r`: a zero-width space between two backticks.
pub fn glue_inline_boundary(l: &str, r: &str) -> String {
    if l.ends_with('`') && r.starts_with('`') {
        format!("{l}\u{200b}{r}")
    } else {
        format!("{l}{r}")
    }
}

/// `joinInlines parts`: the last line of each part glued to the first of the next.
pub fn join_inlines(parts: &[Vec<String>]) -> Vec<String> {
    let mut acc: Vec<String> = Vec::new();
    for next in parts {
        if next.is_empty() {
            continue;
        }
        if acc.is_empty() {
            acc = next.clone();
        } else {
            let last = acc.len() - 1;
            acc[last] = glue_inline_boundary(&acc[last], &next[0]);
            acc.extend(next[1..].iter().cloned());
        }
    }
    acc
}

/// `midLineSpecial c next?`.
pub fn mid_line_special(c: char, next: Option<char>) -> bool {
    match c {
        '!' => next == Some('['),
        _ => "*_`<[]{}()#".contains(c),
    }
}

/// `markerPrefixSpecial prev? c next?`.
pub fn marker_prefix_special(prev: Option<char>, c: char, next: Option<char>) -> bool {
    let ends_marker = next == Some(' ') || next.is_none();
    match c {
        '>' => true,
        '-' | '+' => ends_marker,
        '.' => prev.is_some_and(|p| p.is_ascii_digit()) && ends_marker,
        _ => mid_line_special(c, next),
    }
}

/// `escape s`: Markdown's special characters escaped (line-start markers in the leading run).
pub fn escape(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    let mut prev: Option<char> = None;
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if marker_prefix_special(prev, c, next) {
            out.push('\\');
        }
        out.push(c);
        prev = Some(c);
        i += 1;
        if !(c.is_ascii_digit() || "> -+. \t".contains(c)) {
            break;
        }
    }
    while i < chars.len() {
        let c = chars[i];
        let next = chars.get(i + 1).copied();
        if mid_line_special(c, next) {
            out.push('\\');
        }
        out.push(c);
        i += 1;
    }
    out
}

/// `longestBacktickRun str`.
pub fn longest_backtick_run(s: &str) -> usize {
    let (mut longest, mut current) = (0, 0);
    for c in s.chars() {
        if c == '`' {
            current += 1;
        } else {
            longest = longest.max(current);
            current = 0;
        }
    }
    longest.max(current)
}

/// `fenceFor atLeast str`.
pub fn fence_for(at_least: usize, s: &str) -> String {
    "`".repeat(at_least.max(longest_backtick_run(s)) + 1)
}

/// `quoteCode str`.
pub fn quote_code(s: &str) -> String {
    let ticks = fence_for(0, s);
    let body = if s.starts_with('`') || s.ends_with('`') {
        format!(" {s} ")
    } else {
        s.to_owned()
    };
    format!("{ticks}{body}{ticks}")
}

/// `splitNewlines str`.
pub fn split_newlines(s: &str) -> Vec<String> {
    s.split('\n').map(str::to_owned).collect()
}

/// `codeBlockLines str`: a fenced code block.
pub fn code_block_lines(s: &str) -> Vec<String> {
    let fence = fence_for(2, s);
    let mut body = split_newlines(s);
    if body.last().is_some_and(|l| l.is_empty()) {
        body.pop();
    }
    let mut v = vec![fence.clone()];
    v.extend(body);
    v.push(fence);
    v
}

/// Port entries of `Lean.DocString.Markdown`, with abi-gen's signatures.
pub mod entries {
    use lean_obj::{LArray, LString, Nat};

    fn strings(a: &LArray<LString>) -> Vec<String> {
        a.iter().map(|s| s.as_str().to_owned()).collect()
    }

    fn larray(v: Vec<String>) -> LArray<LString> {
        LArray::from_vec(v.iter().map(|s| LString::new(s)).collect())
    }

    /// `trimEndSpaces`.
    pub fn trim_end_spaces(s: LString) -> LString {
        LString::new(&super::trim_end_spaces(s.as_str()))
    }
    /// `prefixLines`.
    pub fn prefix_lines(p: LString, lines: LArray<LString>) -> LArray<LString> {
        larray(super::prefix_lines(p.as_str(), &strings(&lines)))
    }
    /// `prefixListLines`.
    pub fn prefix_list_lines(
        head: LString,
        rest: LString,
        lines: LArray<LString>,
    ) -> LArray<LString> {
        larray(super::prefix_list_lines(
            head.as_str(),
            rest.as_str(),
            &strings(&lines),
        ))
    }
    /// `joinBlocks`.
    pub fn join_blocks(blocks: &LArray<LArray<LString>>) -> LArray<LString> {
        let v: Vec<Vec<String>> = blocks.iter().map(strings).collect();
        larray(super::join_blocks(&v))
    }
    /// `glueInlineBoundary`.
    pub fn glue_inline_boundary(l: LString, r: &LString) -> LString {
        LString::new(&super::glue_inline_boundary(l.as_str(), r.as_str()))
    }
    /// `joinInlines`.
    pub fn join_inlines(parts: &LArray<LArray<LString>>) -> LArray<LString> {
        let v: Vec<Vec<String>> = parts.iter().map(strings).collect();
        larray(super::join_inlines(&v))
    }
    /// `escape`.
    pub fn escape(s: &LString) -> LString {
        LString::new(&super::escape(s.as_str()))
    }
    /// `longestBacktickRun`.
    pub fn longest_backtick_run(s: &LString) -> Nat {
        Nat::small(super::longest_backtick_run(s.as_str()))
    }
    /// `fenceFor`.
    pub fn fence_for(at_least: Nat, s: &LString) -> LString {
        LString::new(&super::fence_for(
            at_least.to_small().unwrap_or(usize::MAX),
            s.as_str(),
        ))
    }
    /// `quoteCode`.
    pub fn quote_code(s: LString) -> LString {
        LString::new(&super::quote_code(s.as_str()))
    }
    /// `splitNewlines`.
    pub fn split_newlines(s: LString) -> LArray<LString> {
        larray(super::split_newlines(s.as_str()))
    }
    /// `codeBlockLines`.
    pub fn code_block_lines(s: LString) -> LArray<LString> {
        larray(super::code_block_lines(s.as_str()))
    }
}

// ---------------------------------------------------------------------------------------------
// Whitespace around inline trees, renderer registries

use lean_containers::TreeMapExt as _;
use lean_obj::{LArray, LString, Obj};
use lean_types::init::prelude::Name;
use lean_types::lean::doc_string::types::{Inline, InlineApi, InlineView};
use lean_types::lean_std::data::tree_map::basic::TreeMap;

type Inl = Inline<Obj>;

fn is_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

fn concat_items(i: &Inl) -> Option<Vec<Inl>> {
    match i.view() {
        InlineView::Concat { content } => Some(content.iter().cloned().collect()),
        _ => None,
    }
}

/// `Inline.empty`.
fn empty() -> Inl {
    Inline::concat(LArray::new())
}

/// `x ++ y` on inlines (`instance : Append (Inline i)`).
pub fn inline_append(x: Inl, y: Inl) -> Inl {
    match (concat_items(&x), concat_items(&y)) {
        (Some(xs), _) if xs.is_empty() => y,
        (_, Some(ys)) if ys.is_empty() => x,
        (Some(mut xs), Some(ys)) => {
            xs.extend(ys);
            Inline::concat(LArray::from_vec(xs))
        }
        (Some(mut xs), None) => {
            xs.push(y);
            Inline::concat(LArray::from_vec(xs))
        }
        (None, Some(ys)) => {
            let mut v = vec![x];
            v.extend(ys);
            Inline::concat(LArray::from_vec(v))
        }
        (None, None) => Inline::concat(LArray::from_vec(vec![x, y])),
    }
}

/// `trimLeft.go`: the leading whitespace of a list of inlines, and the rest.
pub fn trim_left_go(items: &[Inl]) -> (String, Inl) {
    let Some((head, more)) = items.split_first() else {
        return (String::new(), empty());
    };
    match head.view() {
        InlineView::Text { string } => {
            let s = string.as_str();
            if s.chars().all(is_ws) {
                let (pre, post) = trim_left_go(more);
                (format!("{s}{pre}"), post)
            } else {
                let cut = s.find(|c: char| !is_ws(c)).unwrap_or(s.len());
                let rest = Inline::concat(LArray::from_vec(more.to_vec()));
                (
                    s[..cut].to_owned(),
                    inline_append(Inline::text(LString::new(&s[cut..])), rest),
                )
            }
        }
        InlineView::Concat { content } => {
            let mut v: Vec<Inl> = content.iter().cloned().collect();
            v.extend(more.iter().cloned());
            trim_left_go(&v)
        }
        _ => (
            String::new(),
            inline_append(
                head.clone(),
                Inline::concat(LArray::from_vec(more.to_vec())),
            ),
        ),
    }
}

/// `trimLeft inline`.
pub fn trim_left(inline: Inl) -> (String, Inl) {
    trim_left_go(&[inline])
}

/// `trimRight.go`: the trailing whitespace of an array of inlines, and the rest.
pub fn trim_right_go(mut xs: Vec<Inl>) -> (Inl, String) {
    let Some(last) = xs.last().cloned() else {
        return (empty(), String::new());
    };
    match last.view() {
        InlineView::Text { string } => {
            let s = string.as_str();
            xs.pop();
            if s.chars().all(is_ws) {
                let (pre, post) = trim_right_go(xs);
                (pre, format!("{post}{s}"))
            } else {
                let cut = s
                    .rfind(|c: char| !is_ws(c))
                    .map(|i| i + s[i..].chars().next().map_or(1, char::len_utf8))
                    .unwrap_or(0);
                xs.push(Inline::text(LString::new(&s[..cut])));
                (Inline::concat(LArray::from_vec(xs)), s[cut..].to_owned())
            }
        }
        InlineView::Concat { content } => {
            xs.pop();
            xs.extend(content.iter().cloned());
            trim_right_go(xs)
        }
        _ => (Inline::concat(LArray::from_vec(xs)), String::new()),
    }
}

/// `trimRight inline`.
pub fn trim_right(inline: Inl) -> (Inl, String) {
    trim_right_go(vec![inline])
}

/// `foldEntries init es`: every `(tag, renderer)` pair inserted in order.
pub fn fold_entries(
    init: TreeMap<Name, Name>,
    es: &LArray<LArray<lean_types::Prod<Name, Name>>>,
) -> TreeMap<Name, Name> {
    use lean_types::ProdApi;
    es.iter().fold(init, |m, arr| {
        arr.iter().fold(m, |m, p| {
            m.insert(
                lean_containers::name::quick_cmp,
                p.fst().clone(),
                p.snd().clone(),
            )
        })
    })
}

/// Port entries of the whitespace and registry helpers, with abi-gen's signatures.
pub mod entries2 {
    use super::*;
    use lean_types::prelude::*;
    use lean_types::{Prod, ProdApi};

    /// `midLineSpecial`.
    pub fn mid_line_special(c: char, next: &lean_types::Option<lean_types::Boxed<u32>>) -> bool {
        super::mid_line_special(c, opt_char(next))
    }
    /// `markerPrefixSpecial`.
    pub fn marker_prefix_special(
        prev: &lean_types::Option<lean_types::Boxed<u32>>,
        c: char,
        next: &lean_types::Option<lean_types::Boxed<u32>>,
    ) -> bool {
        super::marker_prefix_special(opt_char(prev), c, opt_char(next))
    }
    fn opt_char(o: &lean_types::Option<lean_types::Boxed<u32>>) -> Option<char> {
        use lean_types::BoxedApi;
        o.get().and_then(|b| char::from_u32(b.get()))
    }
    /// `trimLeft.go`.
    pub fn trim_left_go(items: lean_types::List<Inl>) -> Prod<LString, Inl> {
        let v: Vec<Inl> = items.iter().cloned().collect();
        let (s, i) = super::trim_left_go(&v);
        Prod::new(LString::new(&s), i)
    }
    /// `trimLeft`.
    pub fn trim_left(inline: Inl) -> Prod<LString, Inl> {
        let (s, i) = super::trim_left(inline);
        Prod::new(LString::new(&s), i)
    }
    /// `trimRight.go`.
    pub fn trim_right_go(xs: LArray<Inl>) -> Prod<Inl, LString> {
        let (i, s) = super::trim_right_go(xs.iter().cloned().collect());
        Prod::new(i, LString::new(&s))
    }
    /// `trimRight`.
    pub fn trim_right(inline: Inl) -> Prod<Inl, LString> {
        let (i, s) = super::trim_right(inline);
        Prod::new(i, LString::new(&s))
    }
    /// `trim`.
    pub fn trim(inline: Inl) -> Prod<LString, Prod<Inl, LString>> {
        let (pre, more) = super::trim_left(inline);
        let (mid, post) = super::trim_right(more);
        Prod::new(LString::new(&pre), Prod::new(mid, LString::new(&post)))
    }
    /// `foldEntries`.
    pub fn fold_entries(init: Obj, es: &LArray<LArray<Prod<Name, Name>>>) -> Obj {
        super::fold_entries(TreeMap::from_obj(init), es).into_obj()
    }
    #[allow(dead_code)]
    fn _p(p: &Prod<Name, Name>) -> &Name {
        p.fst()
    }
}
