//! Port of `Lean/Server/FileWorker/ExampleHover.lean`: hover Markdown for docstring examples.

use lean_obj::{LArray, LString, Nat};

/// `Lean.Server.FileWorker.Hover.addCommentAt indent line`: `-- ` inserted at column `indent`
/// of a line with content (lines of spaces unchanged).
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.ExampleHover.0.Lean.Server.FileWorker.Hover.addCommentAt"
)]
pub fn hover_add_comment_at(indent: Nat, line: LString) -> LString {
    let n = indent.to_small().unwrap_or(usize::MAX);
    let s = line.as_str();
    let bytes = s.as_bytes();
    let mut iter = 0;
    for _ in 0..n {
        if iter < bytes.len() {
            if bytes[iter] == b' ' {
                iter += 1;
            } else {
                break;
            }
        } else {
            return line;
        }
    }
    let remaining = &s[iter..];
    if remaining.chars().all(|c| c == ' ') {
        return line;
    }
    let mut out = " ".repeat(n);
    out.push_str("-- ");
    out.push_str(remaining);
    LString::new(&out)
}

/// `Lean.Server.FileWorker.Hover.lines s`: the lines of `s`, newlines kept.
#[lean_obj::lean_export(
    "_private.Lean.Server.FileWorker.ExampleHover.0.Lean.Server.FileWorker.Hover.lines",
    boxed
)]
pub fn hover_lines(s: &LString) -> LArray<LString> {
    let s = s.as_str();
    let mut result = Vec::new();
    let mut line_start = 0;
    for (i, c) in s.char_indices() {
        if c == '\n' {
            result.push(LString::new(&s[line_start..i + 1]));
            line_start = i + 1;
        }
    }
    if line_start != s.len() {
        result.push(LString::new(&s[line_start..]));
    }
    LArray::from_vec(result)
}

/// The state of `rewriteExamples` (`RWState`).
enum RwState {
    Normal,
    NonOutput(usize),
    Output(usize, usize),
}

/// `Lean.Server.FileWorker.Hover.rewriteExamples docstring`: the lines of `output` code blocks
/// commented out.
#[lean_obj::lean_export("Lean.Server.FileWorker.Hover.rewriteExamples", boxed)]
pub fn hover_rewrite_examples(docstring: &LString) -> LString {
    let lines = hover_lines(docstring);
    let mut result = String::new();
    let mut in_output = RwState::Normal;
    for l in lines.iter() {
        let ls = l.as_str();
        let indent = ls.bytes().take_while(|b| *b == b' ').count();
        let mut l2 = ls.trim_start_matches([' ', '\t', '\r', '\n']);
        if l2.starts_with("```") {
            let count = l2.bytes().take_while(|b| *b == b'`').count();
            l2 = l2.trim_start_matches('`');
            l2 = l2.trim_start_matches(' ');
            match in_output {
                RwState::Normal => {
                    in_output = if l2.starts_with("output") {
                        RwState::Output(indent, count)
                    } else {
                        RwState::NonOutput(count)
                    };
                    result.push_str(ls);
                }
                RwState::Output(i, c) => {
                    if c == count {
                        in_output = RwState::Normal;
                        result.push_str(ls);
                    } else {
                        result.push_str(hover_add_comment_at(Nat::small(i), l.clone()).as_str());
                    }
                }
                RwState::NonOutput(c) => {
                    if c == count {
                        in_output = RwState::Normal;
                    }
                    result.push_str(ls);
                }
            }
        } else {
            match in_output {
                RwState::Output(i, _) => {
                    result.push_str(hover_add_comment_at(Nat::small(i), l.clone()).as_str());
                }
                _ => result.push_str(ls),
            }
        }
    }
    LString::new(&result)
}
