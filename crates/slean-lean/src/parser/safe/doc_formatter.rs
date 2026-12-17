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
        || crate::parser::safe::doc_syntax::entries::verso_code_boundary_spaces(
            lean_obj::LString::new(value),
        )
    {
        format!(" {value} ")
    } else {
        value.to_owned()
    };
    let delim = "`".repeat(longest_backtick_run(&padded) + 1);
    format!("{delim}{padded}{delim}")
}

/// `blank s`: only whitespace.
pub fn blank(s: &str) -> bool {
    s.chars().all(|c| matches!(c, ' ' | '\t' | '\r' | '\n'))
}

/// `indentation s`: the leading spaces.
pub fn indentation(s: &str) -> usize {
    s.chars().take_while(|c| *c == ' ').count()
}

/// `endsWithEscapedNewline s`: a final newline after an odd number of backslashes.
pub fn ends_with_escaped_newline(s: &str) -> bool {
    match s.strip_suffix('\n') {
        Some(rest) => rest.chars().rev().take_while(|c| *c == '\\').count() % 2 == 1,
        None => false,
    }
}

/// `trailingLineEndings s`: how many line endings `s` ends with, up to 2.
pub fn trailing_line_endings(s: &str) -> usize {
    if !s.ends_with('\n') || ends_with_escaped_newline(s) {
        return 0;
    }
    let s = &s[..s.len() - 1];
    if !s.ends_with('\n') || ends_with_escaped_newline(s) {
        1
    } else {
        2
    }
}

/// `String.lines`: split at `\n`, dropping a `\r` before it.
fn lines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut rest = s;
    while !rest.is_empty() {
        match rest.find('\n') {
            Some(i) => {
                let line = &rest[..i];
                out.push(line.strip_suffix('\r').unwrap_or(line));
                rest = &rest[i + 1..];
            }
            None => {
                out.push(rest);
                rest = "";
            }
        }
    }
    out
}

/// `reindented i src`: `src` with its common indentation replaced by `i` spaces and its blank
/// lines kept between non-blank ones.
pub fn reindented(i: usize, src: &str) -> String {
    let ls = lines(src);
    let common = ls
        .iter()
        .filter(|l| !blank(l))
        .map(|l| indentation(l))
        .min()
        .unwrap_or(0);
    let mut out = String::new();
    let mut pending = 0usize;
    for l in ls {
        if blank(l) {
            if !out.is_empty() {
                pending += 1;
            }
        } else {
            if !out.is_empty() {
                out.push_str(&"\n".repeat(pending + 1));
            }
            pending = 0;
            out.push_str(&" ".repeat(i));
            out.extend(l.chars().skip(common));
        }
    }
    out
}

/// Port entries of `Lean.DocString.Formatter`, with abi-gen's signatures.
pub mod entries {
    use lean_obj::LString;

    /// `textString`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.textString",
        boxed
    )]
    pub fn text_string(at_line_start: bool, value: LString) -> LString {
        LString::new(&super::text_string(at_line_start, value.as_str()))
    }
    /// `codeString`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.codeString")]
    pub fn code_string(value: LString) -> LString {
        LString::new(&super::code_string(value.as_str()))
    }
}

/// Entries over slices and syntax.
pub mod entries2 {
    use lean_obj::{LString, Nat};
    use lean_types::init::data::string::defs::{Slice, SliceView, StringPosApi};
    use lean_types::init::prelude::{Syntax, SyntaxView};
    use lean_types::prelude::*;

    fn slice_str(s: &Slice) -> String {
        let SliceView {
            str,
            start_inclusive,
            end_exclusive,
            ..
        } = s.view();
        let (b, e) = (
            super::super::types::pos_usize(start_inclusive.offset()),
            super::super::types::pos_usize(end_exclusive.offset()),
        );
        str.as_str().get(b..e).unwrap_or("").to_owned()
    }

    /// `endsWithEscapedNewline`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.endsWithEscapedNewline",
        boxed
    )]
    pub fn ends_with_escaped_newline(s: Slice) -> bool {
        super::ends_with_escaped_newline(&slice_str(&s))
    }
    /// `trailingLineEndings`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.trailingLineEndings"
    )]
    pub fn trailing_line_endings(s: Slice) -> Nat {
        Nat::small(super::trailing_line_endings(&slice_str(&s)))
    }
    /// `blank`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.blank", boxed)]
    pub fn blank(s: &Slice) -> bool {
        super::blank(&slice_str(s))
    }
    /// `indentation`.
    #[lean_obj::lean_export(
        "_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.indentation",
        boxed
    )]
    pub fn indentation(s: &Slice) -> Nat {
        Nat::small(super::indentation(&slice_str(s)))
    }
    /// `reindented`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.reindented")]
    pub fn reindented(i: Nat, src: LString) -> LString {
        LString::new(&super::reindented(
            i.to_small().unwrap_or(usize::MAX),
            src.as_str(),
        ))
    }

    fn stx_string(stx: &Syntax) -> String {
        slean_init::core_data::init::data::format::basic::pretty(
            slean_init::core_data::init::data::format::syntax::syntax_format_stx(
                stx.clone(),
                lean_types::Option::none(),
                false,
            ),
            slean_init::lean_globals::init::data::format::basic::DEF_WIDTH.get(),
            Nat::small(0),
            Nat::small(0),
        )
        .as_str()
        .to_owned()
    }

    /// `atomString`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.atomString")]
    pub fn atom_string(stx: Syntax) -> LString {
        match stx.view() {
            SyntaxView::Node { args, .. } if args.len() == 1 => {
                atom_string(args.iter().next().cloned().unwrap())
            }
            SyntaxView::Atom { val, .. } => val.clone(),
            _ => LString::new(&format!("NON-ATOM {}", stx_string(&stx))),
        }
    }
    /// `identString`.
    #[lean_obj::lean_export("_private.Lean.DocString.Formatter.0.Lean.Doc.Parser.identString")]
    pub fn ident_string(stx: Syntax) -> LString {
        match stx.view() {
            SyntaxView::Node { args, .. } if args.len() == 1 => {
                ident_string(args.iter().next().cloned().unwrap())
            }
            // v4.35 and earlier keep the macro scopes
            SyntaxView::Ident { val, .. } if slean_version::LEAN_MINOR < 36 => {
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    val.clone(),
                    true,
                )
            }
            SyntaxView::Ident { val, .. } => {
                slean_init::core_data::init::data::to_string::name::name_to_string(
                    slean_init::core_data::init::prelude::name_erase_macro_scopes(val),
                    true,
                )
            }
            _ => LString::new(&format!("NON-IDENT {}", stx_string(&stx))),
        }
    }
}
