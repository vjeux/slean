//! Port of Lean v4.38.0-rc2's `src/Lean/Fmt/Formatters/Lean/Parser/StrInterpolation.lean` (Copyright Lean FRO, Apache 2.0):
//! the formatter of interpolated string literals.

use crate::fmt::formatters::lean::parser::term::fmt_str::{self, Element};
use crate::fmt::formatters::prelude::*;
use lean_types::OptionApi as _;
use lean_types::lean::fmt::fmt_m::attribute::TaggedDocApi as _;
use lean_types::lean::fmt::formatters::lean::parser::term::ElementApi as _;

crate::static_name! {
    K_INTERPOLATED_STR_LIT = "interpolatedStrLitKind";
}

/// Formats an interpolated string literal like `fmtStr`, with the interpolations rendered as
/// flattened word-like units. When even placing an interpolation on its own line overflows the
/// page width, the interpolation is broken apart according to the formatting of the interpolated
/// pattern, with no other content surrounding it on its lines.
#[lean_obj::builtin_fmt(
    "interpolatedStrKind",
    decl = "Lean.Fmt.fmtInterpolatedStr",
    lean_src = "Lean/Fmt/Formatters/Lean/Parser/StrInterpolation.lean:22"
)]
#[lean_obj::lean_export("Lean.Fmt.fmtInterpolatedStr", boxed)]
pub fn fmt_interpolated_str(stx: Syntax, ctx: &Context, st: State) -> Obj {
    run(ctx, st, |m| {
        let chunks = args(&stx);
        // Alternating literal chunks and interpolated patterns, starting and ending with a chunk.
        if chunks.len() % 2 != 1 {
            return Err(partial_formatter());
        }
        let mut elems: Vec<Element> = Vec::new();
        for (i, chunk) in chunks.iter().enumerate() {
            if i % 2 == 1 {
                let term = fmt(m, chunk.clone())?;
                elems.push(Element::interp(term.doc().clone()));
                continue;
            }
            let val = slean_init::core_data::init::meta::defs::syntax_is_lit_q(
                K_INTERPOLATED_STR_LIT.get(),
                chunk,
            );
            let Some(val) = val.get() else {
                return Err(partial_formatter());
            };
            let val = val.as_str();
            // The literal chunks include their delimiters: the first chunk starts with `"` and
            // all others with `}`; the last chunk ends with `"` and all others with `{`.
            let first_delimiter = if i == 0 { '"' } else { '}' };
            let last_delimiter = if i == chunks.len() - 1 { '"' } else { '{' };
            if !(val.chars().count() >= 2
                && val.starts_with(first_delimiter)
                && val.ends_with(last_delimiter))
            {
                return fmt_atomic(m, stx);
            }
            let chars: Vec<char> = val.chars().collect();
            let Some(new_elems) = fmt_str::lex(&chars[1..chars.len() - 1], elems) else {
                return fmt_atomic(m, stx);
            };
            elems = new_elems;
        }
        let doc = p::tagged_text(m, fmt_str::build(&elems), &stx);
        Ok(l::str_lit(p::empty(), doc))
    })
}
