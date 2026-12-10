//! Formatters and parenthesizers of Lean v4.36.0's `src/Lean/Parser/Extra.lean` (Copyright
//! Microsoft Corporation, Apache 2.0) that `grammar-gen --emit-pp` does not generate, by hand on
//! lean-obj's safe API.

use crate::gen_pp::extra::{
    symbol_formatter, symbol_parenthesizer, with_antiquot_splice_and_suffix_formatter,
    with_antiquot_splice_and_suffix_parenthesizer,
};
use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::monad::{FormatterFamily, FormatterM, ParenthesizerFamily, ParenthesizerM};
use lean_types::prelude::*;

fn sep_by_kind() -> Name {
    Name::str(Name::anonymous(), LString::new("sepBy"))
}

/// `sep.trimAscii.copy ++ "*"`: the separator without its ASCII whitespace (`Char.isWhitespace`:
/// space, tab, CR, LF), then `*`.
fn splice_suffix(sep: &LString) -> LString {
    let t = sep
        .as_str()
        .trim_matches(|c: char| matches!(c, ' ' | '\t' | '\r' | '\n'));
    LString::new(&format!("{t}*"))
}

/// `Lean.Parser.sepByElemParser.formatter p sep`.
pub fn sep_by_elem_parser_formatter(
    m: &mut FormatterM<'_>,
    p: Obj,
    sep: LString,
) -> Result<(), Exception> {
    let suffix = splice_suffix(&sep);
    let sym = Closure::from_monadic_fn::<FormatterFamily>(0, move |m, _| {
        symbol_formatter(m, suffix.clone())
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    with_antiquot_splice_and_suffix_formatter(m, sep_by_kind(), p, sym.into_obj())
}

/// `Lean.Parser.sepByElemParser.parenthesizer p sep`.
pub fn sep_by_elem_parser_parenthesizer(
    m: &mut ParenthesizerM<'_>,
    p: Obj,
    sep: LString,
) -> Result<(), Exception> {
    let suffix = splice_suffix(&sep);
    let sym = Closure::from_monadic_fn::<ParenthesizerFamily>(0, move |m, _| {
        symbol_parenthesizer(m, suffix.clone())
            .map(|()| Obj::boxed(0))
            .map_err(Value::into_obj)
    });
    with_antiquot_splice_and_suffix_parenthesizer(m, sep_by_kind(), p, sym.into_obj())
}

/// `Lean.PrettyPrinter.Formatter.parseToken s` (`src/Lean/PrettyPrinter/Formatter.lean`): the
/// state after parsing whitespace then a token of `s` (comment tokens included), with the
/// formatter's token table.
pub fn parse_token(
    m: &mut FormatterM<'_>,
    s: LString,
) -> Result<lean_types::lean::parser::types::ParserState, Exception> {
    use lean_types::lean::parser::types::{
        CacheableParserContext, CacheableParserContextApi as _, InputContext, InputContextApi as _,
        ParserContext, ParserContextApi as _, ParserContextCore, ParserContextCoreApi as _,
        ParserModuleContext, ParserModuleContextApi as _, ParserStateApi as _,
    };
    use slean_core::rt::core_m::CoreOps as _;
    let file_map = lean_calls::lean::data::position::of_string(LString::new(""));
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
        lean_obj::LArray::new(),
    );
    let c = ParserContext::mk(ParserContextCore::mk(ictx, pmctx, cc, tokens));
    let st = lean_calls::lean::parser::extension::mk_parser_state(&s);
    // `andthenFn whitespace (tokenFn [])`
    let st = lean_calls::lean::parser::basic::whitespace(c.clone(), st);
    if st.error_msg().get().is_some() {
        return Ok(st);
    }
    Ok(lean_calls::lean::parser::basic::token_fn(
        lean_types::List::nil(),
        c,
        st,
    ))
}
