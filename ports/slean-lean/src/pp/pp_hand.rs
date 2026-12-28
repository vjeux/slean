//! Ports of hand-written pretty-printer helpers of Lean v4.36.0's `src/Lean/PrettyPrinter/Formatter.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API.

use lean_obj::{LString, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::lean::pretty_printer::formatter::ContextApi;
use lean_types::monad::FormatterM;
use lean_types::prelude::*;

/// `Lean.PrettyPrinter.Formatter.parseToken s` (`src/Lean/PrettyPrinter/Formatter.lean`): the
/// state after parsing whitespace then a token of `s` (comment tokens included), with the
/// formatter's token table.
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.parseToken", boxed, red_arg(x0, x1 borrowed, x3 borrowed, x4 borrowed, void), red_arg_boxed)]
pub fn parse_token(
    m: &mut FormatterM<'_>,
    s: LString,
) -> Result<lean_types::lean::parser::types::ParserState, Exception> {
    use crate::core::rt::core_m::CoreOps as _;
    use lean_types::lean::parser::types::{
        CacheableParserContext, CacheableParserContextApi as _, InputContext, InputContextApi as _,
        ParserContext, ParserContextApi as _, ParserContextCore, ParserContextCoreApi as _,
        ParserModuleContext, ParserModuleContextApi as _, ParserStateApi as _,
    };
    let file_map = crate::data::data::position::of_string(LString::new(""));
    let end = lean_types::init::prelude::PosRaw::from_obj(
        lean_obj::Nat::small(s.as_str().len()).into_obj(),
    );
    let ictx = InputContext::mk(s.clone(), LString::new(""), file_map, end);
    let pmctx = ParserModuleContext::mk(
        m.inner().env().clone(),
        m.inner().options().clone(),
        Name::anonymous(),
        lean_types::List::nil(),
    );
    let tokens = m.ctx().table().clone();
    // `ParserFn.run`: `{ pmctx with prec := 0, toInputContext := ictx, tokens }`
    let cc = CacheableParserContext::mk(
        lean_obj::Nat::small(0),
        lean_obj::Nat::small(0),
        false,
        lean_types::Option::none(),
        lean_types::Option::none(),
    );
    let c = ParserContext::mk(ParserContextCore::mk(ictx, pmctx, cc, tokens));
    let st = crate::parser::safe::extension::mk_parser_state(&s);
    // `andthenFn whitespace (tokenFn [])`
    let st = crate::parser::safe::entries::whitespace(c.clone(), st);
    if st.error_msg().get().is_some() {
        return Ok(st);
    }
    Ok(crate::parser::safe::entries::token_fn(
        lean_types::List::nil(),
        c,
        st,
    ))
}

/// `Lean.PrettyPrinter.Formatter.mkAntiquot.formatter name kind anonymous isPseudoKind`
/// (`src/Lean/Parser.lean`, `@[export lean_mk_antiquot_formatter]`): `Parser.mkAntiquot.formatter`,
/// whose port slean-grammar generates (reached through its symbol).
#[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.mkAntiquot.formatter", symbol = "lean_mk_antiquot_formatter", owned_slots = [0, 1, 2, 3], boxed)]
pub fn mk_antiquot_formatter(
    m: &mut FormatterM<'_>,
    name: LString,
    kind: Name,
    anonymous: bool,
    is_pseudo_kind: bool,
) -> Result<(), Exception> {
    crate::grammar::gen_pp::extra::mk_antiquot_formatter(m, name, kind, anonymous, is_pseudo_kind)?;
    Ok(())
}

/// `Lean.PrettyPrinter.Parenthesizer.mkAntiquot.parenthesizer` (`lean_mk_antiquot_parenthesizer`):
/// `Parser.mkAntiquot.parenthesizer`.
#[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.mkAntiquot.parenthesizer", symbol = "lean_mk_antiquot_parenthesizer", owned_slots = [0, 1, 2, 3], boxed)]
pub fn mk_antiquot_parenthesizer(
    m: &mut lean_types::monad::ParenthesizerM<'_>,
    name: LString,
    kind: Name,
    anonymous: bool,
    is_pseudo_kind: bool,
) -> Result<(), Exception> {
    crate::grammar::gen_pp::extra::mk_antiquot_parenthesizer(
        m,
        name,
        kind,
        anonymous,
        is_pseudo_kind,
    )?;
    Ok(())
}
