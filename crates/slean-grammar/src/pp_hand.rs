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

/// `Lean.Parser.sepByIndent.formatter p _sep pSep` (`src/Lean/Parser/Extra.lean`): the items and
/// separators right to left (a missing separator is a newline, but after the last item), then an
/// `align` when some separator is a newline.
pub fn sep_by_indent_formatter(
    m: &mut FormatterM<'_>,
    p: Obj,
    _sep: &LString,
    p_sep: Obj,
) -> Result<(), Exception> {
    use lean_types::init::prelude::SyntaxView;
    use slean_pp::formatter as f;
    let stx = f::get_cur(m);
    let n = f::args_len(&stx);
    let args: Vec<lean_types::init::prelude::Syntax> = match stx.view() {
        SyntaxView::Node { args, .. } => args.iter().cloned().collect(),
        _ => Vec::new(),
    };
    let null = Name::str(Name::anonymous(), LString::new("null"));
    // `n.matchesNull 0`: a `null` node without arguments
    let matches_null = |s: &lean_types::init::prelude::Syntax| match s.view() {
        SyntaxView::Node { kind, args, .. } => *kind == null && args.is_empty(),
        _ => false,
    };
    let has_newline_sep = (0..n).any(|i| i % 2 == 1 && matches_null(&args[i]) && i != n - 1);
    let p = Closure::from_obj(p);
    let p_sep = Closure::from_obj(p_sep);
    f::visit_args_with(m, |m| {
        for i in (0..n).rev() {
            if i % 2 == 0 {
                f::run(m, &p)?;
            } else {
                f::or_else(
                    m,
                    |m| f::run(m, &p_sep),
                    |m| {
                        // if the final separator is a newline, skip it
                        if i != n - 1 {
                            f::push_whitespace(
                                m,
                                lean_types::init::data::format::basic::Format::text(LString::new(
                                    "\n",
                                )),
                            )?;
                        }
                        f::go_left(m);
                        Ok(Obj::boxed(0))
                    },
                )?;
            }
        }
        Ok(Obj::boxed(0))
    })?;
    if has_newline_sep {
        f::push_align(m, true)?;
    }
    Ok(())
}

/// Whether `stx` is a node of kind `k` (dotted) with `n` arguments (a quotation pattern's check).
fn is_node(stx: &lean_types::init::prelude::Syntax, k: &str, n: usize) -> bool {
    let kind = k
        .split('.')
        .fold(Name::anonymous(), |p, s| Name::str(p, LString::new(s)));
    slean_parser::safe::basic::node_args(stx).len() == n
        && slean_parser::safe::basic::is_of_kind(stx, &kind)
}

/// `Lean.Parser.Term.binderDefault.parenthesizer` (src/Lean/Parser/Term/Basic.lean): the default
/// value parenthesized at `maxPrec` when it is a `by` block (`(binderDefaultM| := by $_)`), to tell
/// it from `binderTactic`, else at 0.
pub fn binder_default_parenthesizer(m: &mut ParenthesizerM<'_>) -> Result<Obj, Exception> {
    use slean_pp::parenthesizer as p;
    let cur = p::get_cur(m);
    let is_by = is_node(&cur, "Lean.Parser.Term.binderDefault", 2)
        && slean_parser::safe::basic::node_args(&cur)
            .get(1)
            .is_some_and(|v| is_node(v, "Lean.Parser.Term.byTactic", 2));
    let prec = lean_obj::Nat::small(if is_by { 1024 } else { 0 });
    p::visit_args_with(m, |m| {
        p::term_parenthesizer(m, &prec)?;
        p::visit_token(m)
    })
}
