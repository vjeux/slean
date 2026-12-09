//! Port of string helpers of Lean v4.36.0's `src/Lean/DocString/Formatter.lean` (Copyright Lean
//! FRO, LLC, Apache 2.0): escaping text and quoting code when Verso docstrings are printed back.

#![forbid(unsafe_code)]

/// `textString.isSpecial`.
fn is_special(c: char) -> bool {
    matches!(
        c,
        '\\' | '*' | '_' | '[' | ']' | '{' | '}' | '`' | '!' | '$' | '\n'
    )
}

/// `textString.needsEscape text`: text that would read as a block marker at a line's start.
fn needs_escape(text: &str) -> bool {
    let after_digits = text.trim_start_matches(|c: char| c.is_ascii_digit());
    text.starts_with(' ')
        || text.starts_with('\t')
        || text.starts_with('#')
        || text.starts_with('>')
        || text == "-"
        || text.starts_with("- ")
        || text == "+"
        || text.starts_with("+ ")
        || text.starts_with(": ")
        || text.starts_with(":::")
        || text.starts_with("%%%")
        || (text.chars().next().is_some_and(|c| c.is_ascii_digit())
            && (after_digits.starts_with('.') || after_digits.starts_with(')'))
            && after_digits.chars().nth(1).is_none_or(|c| c == ' '))
}

/// `textString atLineStart value`.
pub fn text_string(at_line_start: bool, value: &str) -> String {
    let mut text = String::new();
    for c in value.chars() {
        if is_special(c) {
            text.push('\\');
        }
        text.push(c);
    }
    if at_line_start && needs_escape(value) {
        format!("\\{text}")
    } else {
        text
    }
}

fn longest_backtick_run(s: &str) -> usize {
    super::markdown::longest_backtick_run(s)
}

/// `codeString value`: `value` as inline code.
pub fn code_string(value: &str) -> String {
    let padded = if value.is_empty() {
        " ".to_owned()
    } else if value.starts_with('`')
        || value.ends_with('`')
        || lean_calls::lean::doc_string::syntax::verso_code_boundary_spaces(lean_obj::LString::new(
            value,
        ))
    {
        format!(" {value} ")
    } else {
        value.to_owned()
    };
    let delim = "`".repeat(longest_backtick_run(&padded) + 1);
    format!("{delim}{padded}{delim}")
}

/// Port entries of `Lean.DocString.Formatter`, with abi-gen's signatures.
pub mod entries {
    use lean_obj::LString;

    /// `textString`.
    pub fn text_string(at_line_start: bool, value: LString) -> LString {
        LString::new(&super::text_string(at_line_start, value.as_str()))
    }
    /// `codeString`.
    pub fn code_string(value: LString) -> LString {
        LString::new(&super::code_string(value.as_str()))
    }
}
