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
