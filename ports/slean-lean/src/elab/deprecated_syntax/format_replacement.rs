//! Port of Lean v4.37.0's `src/Lean/Elab/DeprecatedSyntax/FormatReplacement.lean` (Copyright (c)
//! 2026 Lean FRO, LLC, Apache 2.0): the text offered to replace the source of deprecated syntax by
//! the output of its `deprecated_syntax` replacement. A term or tactic is parenthesized unless it
//! binds at least as tightly as the deprecated syntax on both sides, and a space is inserted next
//! to an adjacent source token when the formatter's token separation rule requires one.

#![forbid(unsafe_code)]

use lean_obj::{LString, Nat};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::syntax::Range;
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type R<T> = Result<T, Exception>;

crate::name! {
    CAT_TERM = "term",
    CAT_TACTIC = "tactic",
    K_TACTIC_PAREN = "Lean.Parser.Tactic.paren",
    K_TACTIC_SEQ = "Lean.Parser.Tactic.tacticSeq",
    K_TACTIC_SEQ_1_INDENTED = "Lean.Parser.Tactic.tacticSeq1Indented",
}

/// `syntaxPrecedences cat stx` (private): the minimum precedence of the parsers producing `stx` in
/// category `cat`, and the minimum precedence and the category of the nested parser calls that end
/// where `stx` ends, if any (the parenthesizer's state after visiting `stx`).
pub fn syntax_precedences(
    c: &mut CoreM<'_>,
    cat: &Name,
    stx: &Syntax,
) -> R<(Option<Nat>, Option<Nat>, Name)> {
    use lean_obj::monad::MonadHandle as _;
    use lean_types::lean::pretty_printer::parenthesizer::{Context, ContextApi, State, StateApi};
    // `(parenthesizeCategoryCore cat 0 {}).run { stxTrav := .fromSyntax stx }`
    let ctx = Context::mk(Name::anonymous(), false);
    let init = State::mk(
        crate::data::vocab::syntax::traverser_from_syntax(stx.clone()),
        lean_types::Option::none(),
        Name::anonymous(),
        lean_types::Option::none(),
        lean_types::Option::none(),
        Name::anonymous(),
        false,
    );
    let (r, st) = lean_obj::monad::Layer::run(&ctx, init, c.reborrow(), |m2| {
        let mut m3 = m2.reborrow();
        let pm: &mut lean_types::monad::ParenthesizerM<'_> = &mut m3;
        crate::pp::parenthesizer::parenthesize_category_core(pm, cat, &Nat::small(0))
    });
    r?;
    Ok((
        st.min_prec().get().cloned(),
        st.trail_prec().get().cloned(),
        st.trail_cat().clone(),
    ))
}

/// The export of `syntaxPrecedences`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.FormatReplacement.0.Lean.Elab.DeprecatedSyntax.syntaxPrecedences",
    boxed
)]
pub fn entry_syntax_precedences(
    c: &mut CoreM<'_>,
    cat: Name,
    stx: Syntax,
) -> R<lean_types::Prod<lean_types::Option<Nat>, lean_types::Prod<lean_types::Option<Nat>, Name>>> {
    let (min_prec, trail_prec, trail_cat) = syntax_precedences(c, &cat, &stx)?;
    Ok(lean_types::Prod::new(
        lean_types::Option::from_option(min_prec),
        lean_types::Prod::new(lean_types::Option::from_option(trail_prec), trail_cat),
    ))
}

/// `bindsAsTightly cat stx newStx` (private): whether `newStx` binds at least as tightly as `stx`
/// on both sides in category `cat`, so that it parses the same wherever `stx` parses.
pub fn binds_as_tightly(c: &mut CoreM<'_>, cat: &Name, stx: &Syntax, new_stx: &Syntax) -> R<bool> {
    let (min_prec, trail_prec, trail_cat) = syntax_precedences(c, cat, stx)?;
    let (new_min_prec, new_trail_prec, new_trail_cat) = syntax_precedences(c, cat, new_stx)?;
    // Syntax after `stx` was not absorbed by its right end, so it has precedence below `trailPrec`.
    let binds_right = match (new_trail_prec, trail_prec) {
        (None, _) => true,
        (Some(new_trail_prec), Some(trail_prec)) => {
            new_trail_cat == trail_cat && new_trail_prec >= trail_prec
        }
        (Some(_), None) => false,
    };
    // `newMinPrec.getD 0 ≥ minPrec.getD Parser.maxPrec`
    let new_min = new_min_prec.unwrap_or_else(|| Nat::small(0));
    let min = min_prec.unwrap_or_else(|| Nat::small(MAX_PREC));
    Ok(new_min >= min && binds_right)
}

/// `Parser.maxPrec`.
const MAX_PREC: usize = 1024;

/// The export of `bindsAsTightly`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.FormatReplacement.0.Lean.Elab.DeprecatedSyntax.bindsAsTightly",
    boxed
)]
pub fn entry_binds_as_tightly(
    c: &mut CoreM<'_>,
    cat: Name,
    stx: Syntax,
    new_stx: Syntax,
) -> R<bool> {
    binds_as_tightly(c, &cat, &stx, &new_stx)
}

/// `parenthesizeReplacement cat stx newStx` (private): the term or tactic `newStx` in parentheses
/// unless it binds at least as tightly as `stx` (a failure to tell counts as not); other
/// categories unchanged.
pub fn parenthesize_replacement(
    c: &mut CoreM<'_>,
    cat: &Name,
    stx: &Syntax,
    new_stx: Syntax,
) -> R<Syntax> {
    use crate::core::rt::core_m::CoreOps as _;
    if !(cat == CAT_TERM.get() || cat == CAT_TACTIC.get()) {
        return Ok(new_stx);
    }
    // `try bindsAsTightly cat stx newStx catch _ => pure false`
    let binds = lean_obj::except::try_catch(
        c,
        |c| binds_as_tightly(c, cat, stx, &new_stx),
        |_, _| Ok(false),
    )?;
    if binds {
        return Ok(new_stx);
    }
    let main_module = crate::env::environment::main_module(&c.env());
    let scp = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        c.ctx().to_cold().curr_macro_scope().clone()
    };
    let r = {
        use lean_types::lean::core_m::ContextApi as _;
        c.ctx().r#ref().clone()
    };
    let q = crate::elab::quot::Quot::new(&r, main_module, scp);
    if cat == CAT_TERM.get() {
        // `(($(⟨newStx⟩)))`, quoted in `namespace Lean.Elab.DeprecatedSyntax`
        Ok(q.paren(&[&["Lean", "Elab", "DeprecatedSyntax"]], new_stx))
    } else {
        // `(tactic| ($(⟨newStx⟩):tactic))`
        let seq = q.node(
            K_TACTIC_SEQ.get().clone(),
            vec![q.node(
                K_TACTIC_SEQ_1_INDENTED.get().clone(),
                vec![q.null(vec![new_stx])],
            )],
        );
        Ok(q.node(
            K_TACTIC_PAREN.get().clone(),
            vec![q.atom("("), seq, q.atom(")")],
        ))
    }
}

/// The export of `parenthesizeReplacement`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.FormatReplacement.0.Lean.Elab.DeprecatedSyntax.parenthesizeReplacement",
    boxed
)]
pub fn entry_parenthesize_replacement(
    c: &mut CoreM<'_>,
    cat: Name,
    stx: Syntax,
    new_stx: Syntax,
) -> R<Syntax> {
    parenthesize_replacement(c, &cat, &stx, new_stx)
}

/// `Char.isWhitespace`.
fn is_whitespace(ch: char) -> bool {
    matches!(ch, ' ' | '\t' | '\r' | '\n')
}

/// `needsSpaceBetween left right` (private): whether the whitespace-delimited words around the
/// boundary of `left` and `right` need a space between them, by the formatter's token separation
/// rule: the right-most token of the left word (re-lexed from its start, which may lie inside a
/// comment, string or escaped identifier) against the right word.
pub fn needs_space_between(c: &mut CoreM<'_>, left: &str, right: &str) -> R<bool> {
    use crate::core::rt::core_m::CoreOps as _;
    // `left.takeEndWhile (!·.isWhitespace)` and `right.takeWhile (!·.isWhitespace)`
    let start = left.rfind(is_whitespace).map(|i| i + 1).unwrap_or(0);
    let mut left = left[start..].to_owned();
    let right = &right[..right.find(is_whitespace).unwrap_or(right.len())];
    if left.is_empty() || right.is_empty() {
        return Ok(false);
    }
    let table = crate::parser::safe::extension::get_token_table(&c.env());
    // The left word may contain several tokens, e.g. `(-`.
    while !left.is_empty() {
        let parsed = crate::pp::pp_hand::parse_token_core(c, LString::new(&left), table.clone())?;
        let pos = {
            use lean_types::lean::parser::types::ParserStateApi as _;
            parsed.pos().byte_idx().to_small().unwrap_or(usize::MAX)
        };
        if crate::parser::safe::types::has_error(&parsed) || pos == 0 {
            // The window can start inside a comment, string, or escaped identifier.
            let mut rest = left.chars();
            rest.next();
            left = rest.as_str().to_owned();
            continue;
        }
        if pos == left.len() {
            let right_parsed =
                crate::pp::pp_hand::parse_token_core(c, LString::new(right), table.clone())?;
            let right_ident = !crate::parser::safe::types::has_error(&right_parsed)
                && crate::tactic::syntax::is_ident(&stack_back(&right_parsed));
            let left_ident = crate::tactic::syntax::is_ident(&stack_back(&parsed));
            return crate::pp::pp_hand::needs_token_separator(
                c,
                &left,
                right,
                left_ident,
                right_ident,
                table,
            );
        }
        left = left.get(pos..).unwrap_or_default().to_owned();
    }
    Ok(false)
}

/// `s.stxStack.back`.
fn stack_back(s: &lean_types::lean::parser::types::ParserState) -> Syntax {
    use lean_types::lean::parser::types::ParserStateApi as _;
    crate::parser::safe::types::stack_back(s.stx_stack())
}

/// The export of `needsSpaceBetween`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.DeprecatedSyntax.FormatReplacement.0.Lean.Elab.DeprecatedSyntax.needsSpaceBetween",
    boxed
)]
pub fn entry_needs_space_between(
    c: &mut CoreM<'_>,
    left: &lean_types::init::data::string::defs::Slice,
    right: &lean_types::init::data::string::defs::Slice,
) -> R<bool> {
    let left = slean_init::core_data::init::data::string::basic::string_slice_copy(left);
    let right = slean_init::core_data::init::data::string::basic::string_slice_copy(right);
    needs_space_between(c, left.as_str(), right.as_str())
}

/// `formatReplacement cat stx newStx range`: the text replacing the source of `stx` (of category
/// `cat`, at `range`) by `newStx`, parenthesized as needed and pretty-printed at the source's
/// indentation and column, with a space before it or after it when the adjacent source token
/// would otherwise merge with it (not before the trailing trivia of `stx`, which stays in place,
/// nor between an identifier and a following `.`, which continues it as field notation).
pub fn format_replacement(
    c: &mut CoreM<'_>,
    cat: &Name,
    stx: &Syntax,
    new_stx: Syntax,
    range: &Range,
) -> R<LString> {
    use lean_types::init::prelude::PosRawApi as _;
    use lean_types::lean::syntax::RangeApi as _;
    let new_stx = parenthesize_replacement(c, cat, stx, new_stx)?;
    let map = {
        use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
        c.ctx().to_cold().file_map().clone()
    };
    let (indent, column) = crate::meta::try_this::get_indent_and_column(&map, range);
    let suggestion = <lean_types::lean::meta::try_this::SuggestionText as lean_types::lean::meta::try_this::SuggestionTextApi>::tsyntax(
        cat.clone(),
        lean_types::init::prelude::TSyntax::from_obj(new_stx.clone().into_obj()),
    );
    let mut text = crate::meta::try_this::pretty_extra(
        c,
        &suggestion,
        None,
        Nat::small(indent),
        Nat::small(column),
    )?
    .as_str()
    .to_owned();
    let source = {
        use lean_types::lean::data::position::FileMapApi as _;
        map.source().as_str().to_owned()
    };
    // `map.source.pos!` of the range's ends
    let byte = |p: &lean_types::init::prelude::PosRaw| {
        p.byte_idx()
            .to_small()
            .unwrap_or(usize::MAX)
            .min(source.len())
    };
    let (start, stop) = (byte(range.start()), byte(range.stop()));
    if needs_space_between(c, &source[..start], &text)? {
        text = format!(" {text}");
    }
    // The trailing trivia of `stx` stays in place and separates the replacement from the next token
    if !slean_init::core_data::init::meta::defs::syntax_get_trailing_size(stx).is_zero() {
        return Ok(LString::new(&text));
    }
    let suffix = &source[stop..];
    // Qualified identifiers also represent field notation, which requires adjacency to `.`.
    if !(cat == CAT_TERM.get()
        && crate::tactic::syntax::is_ident(&new_stx)
        && suffix.starts_with('.'))
        && needs_space_between(c, &text, suffix)?
    {
        text.push(' ');
    }
    Ok(LString::new(&text))
}

/// The export of `formatReplacement`.
#[lean_obj::lean_export("Lean.Elab.DeprecatedSyntax.formatReplacement", boxed)]
pub fn entry_format_replacement(
    c: &mut CoreM<'_>,
    cat: Name,
    stx: Syntax,
    new_stx: Syntax,
    range: Range,
) -> R<LString> {
    format_replacement(c, &cat, &stx, new_stx, &range)
}
