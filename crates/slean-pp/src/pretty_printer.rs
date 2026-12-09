//! Port of part of Lean v4.36.0's `src/Lean/PrettyPrinter.lean` (Copyright Sebastian Ullrich,
//! Apache 2.0) on lean-obj's safe API: `noContext`, which strips the message contexts from the
//! errors the pretty-printing functions throw.

#![forbid(unsafe_code)]

use lean_obj::LArray;
use lean_types::lean::message::{MessageData, MessageDataApi, MessageDataView};

/// `noContext msg` (private): `msg` without its `withContext` wrappers, kept below the other
/// structural constructors.
pub fn no_context(msg: &MessageData) -> MessageData {
    match msg.view() {
        MessageDataView::WithContext { a1, .. } => no_context(a1),
        MessageDataView::WithNamingContext { a0, a1 } => {
            MessageData::with_naming_context(a0.clone(), no_context(a1))
        }
        MessageDataView::Nest { a0, a1 } => MessageData::nest(a0.clone(), no_context(a1)),
        MessageDataView::Group { a0 } => MessageData::group(no_context(a0)),
        MessageDataView::Compose { a0, a1 } => MessageData::compose(no_context(a0), no_context(a1)),
        MessageDataView::Tagged { a0, a1 } => MessageData::tagged(a0.clone(), no_context(a1)),
        MessageDataView::Trace {
            data,
            msg: header,
            children,
        } => {
            let cs: Vec<MessageData> = children.iter().map(no_context).collect();
            MessageData::trace(data.clone(), no_context(header), LArray::from_vec(cs))
        }
        _ => msg.clone(),
    }
}

/// Port entries of `Lean.PrettyPrinter`, with abi-gen's signatures.
pub mod entries {
    use super::*;

    /// `noContext` (private).
    pub fn no_context(msg: MessageData) -> MessageData {
        super::no_context(&msg)
    }
}

// ---------------------------------------------------------------------------------------------
// `ppCategory` and the category printers

use lean_obj::Obj;
use lean_types::init::data::format::basic::Format;
use lean_types::init::prelude::{Name, NameApi, Syntax, TSyntax};
use lean_types::lean::hygiene::{NameSanitizerState, NameSanitizerStateApi};
use lean_types::monad::CoreM;
use lean_types::prelude::*;

type Exception = lean_types::lean::exception::Exception;

fn cat(parts: &[&str]) -> Name {
    parts.iter().fold(Name::anonymous(), |p, s| {
        Name::str(p, lean_obj::LString::new(s))
    })
}

/// `ppCategory cat stx`: sanitized, parenthesized, formatted.
pub fn pp_category(m: &mut CoreM<'_>, cat_name: Name, stx: Syntax) -> Result<Format, Exception> {
    use lean_containers::tree_map::raw;
    use lean_types::lean::core_m::{ColdApi as _, ContextApi as _};
    let opts = m.ctx().to_cold().options().clone();
    let st = NameSanitizerState::mk(opts, raw::empty(), raw::empty());
    let r = lean_calls::lean::hygiene::sanitize_syntax(stx, st);
    // `StateM.run'`: the result, the final state dropped
    let stx = Syntax::from_obj(
        lean_types::containers::Prod::<Obj, Obj>::from_obj(r)
            .fst()
            .clone(),
    );
    let stx = lean_calls::lean::pretty_printer::parenthesizer::parenthesize_category(
        m,
        cat_name.clone(),
        stx,
    )?;
    lean_calls::lean::pretty_printer::formatter::format_category(m, cat_name, stx)
}

/// Port entries of the category printers.
pub mod entries2 {
    use super::*;

    /// `ppCategory`.
    pub fn pp_category(
        m: &mut CoreM<'_>,
        cat_name: Name,
        stx: Syntax,
    ) -> Result<Format, Exception> {
        super::pp_category(m, cat_name, stx)
    }
    /// `ppTerm`.
    pub fn pp_term(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["term"]), stx.raw().clone())
    }
    /// `ppTactic`.
    pub fn pp_tactic(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["tactic"]), stx.raw().clone())
    }
    /// `ppCommand`.
    pub fn pp_command(m: &mut CoreM<'_>, stx: TSyntax) -> Result<Format, Exception> {
        super::pp_category(m, cat(&["command"]), stx.raw().clone())
    }
}
