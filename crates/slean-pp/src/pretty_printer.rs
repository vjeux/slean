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
