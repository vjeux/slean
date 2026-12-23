//! Ports of `formatterForKindUnsafe` and `parenthesizerForKindUnsafe`
//! (`src/Lean/PrettyPrinter/{Formatter,Parenthesizer}.lean`, Copyright Microsoft Corporation,
//! Apache 2.0) on lean-obj's safe API: a node kind's formatter (parenthesizer) from its attribute,
//! or interpreted from the kind's `ParserDescr`.

use lean_obj::closure::Closure;
use lean_obj::{LString, Obj, Value};
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::Name;
use lean_types::lean::exception::Exception;
use lean_types::monad::{FormatterM, ParenthesizerM};
use lean_types::prelude::*;

lean_obj::import! {
    /// `Formatter.interpretParserDescr'` as a closure (`ParserDescr → CoreM Formatter`).
    pap fn formatter_interp_pap() -> Closure = "l_Lean_PrettyPrinter_Formatter_interpretParserDescr_x27___boxed" / 4;
    /// `Parenthesizer.interpretParserDescr'` as a closure.
    pap fn parenthesizer_interp_pap() -> Closure = "l_Lean_PrettyPrinter_Parenthesizer_interpretParserDescr_x27___boxed" / 4;
}

fn is_missing(k: &Name) -> bool {
    *k == Name::str(Name::anonymous(), LString::new("missing"))
}

/// `formatterForKindUnsafe k`.
pub fn formatter_for_kind_unsafe(m: &mut FormatterM<'_>, k: Name) -> Result<(), Exception> {
    use crate::pp::formatter as f;
    if is_missing(&k) {
        f::push(m, Format::text(LString::new("<missing>")))?;
        f::go_left(m);
        return Ok(());
    }
    let stx = f::get_cur(m);
    let attr = crate::lean_globals::lean::pretty_printer::formatter::FORMATTER_ATTRIBUTE
        .get()
        .clone();
    let p: Obj = crate::pp::pretty_printer::entries_basic::run_for_node_kind(
        m.inner_mut(),
        attr,
        k,
        formatter_interp_pap().into_obj(),
    )?;
    f::with_maybe_tag_with(m, f::get_expr_pos(&stx), |m| {
        Closure::from_obj(p)
            .into_call(m, Vec::new())
            .map_err(Exception::from_obj)
    })?;
    Ok(())
}

/// `parenthesizerForKindUnsafe k`.
pub fn parenthesizer_for_kind_unsafe(m: &mut ParenthesizerM<'_>, k: Name) -> Result<(), Exception> {
    if is_missing(&k) {
        return Ok(());
    }
    let attr = crate::lean_globals::lean::pretty_printer::parenthesizer::PARENTHESIZER_ATTRIBUTE
        .get()
        .clone();
    let p: Obj = crate::pp::pretty_printer::entries_basic::run_for_node_kind(
        m.inner_mut(),
        attr,
        k,
        parenthesizer_interp_pap().into_obj(),
    )?;
    Closure::from_obj(p)
        .into_call(m, Vec::new())
        .map_err(Exception::from_obj)?;
    Ok(())
}

/// Port entries.
pub mod entries {
    use super::*;

    /// `Lean.PrettyPrinter.Formatter.formatterForKindUnsafe`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Formatter.formatterForKindUnsafe", boxed)]
    pub fn formatter_for_kind_unsafe(m: &mut FormatterM<'_>, k: Name) -> Result<(), Exception> {
        super::formatter_for_kind_unsafe(m, k)
    }
    /// `Lean.PrettyPrinter.Parenthesizer.parenthesizerForKindUnsafe`.
    #[lean_obj::lean_export("Lean.PrettyPrinter.Parenthesizer.parenthesizerForKindUnsafe", boxed)]
    pub fn parenthesizer_for_kind_unsafe(
        m: &mut ParenthesizerM<'_>,
        k: Name,
    ) -> Result<(), Exception> {
        super::parenthesizer_for_kind_unsafe(m, k)
    }
}
