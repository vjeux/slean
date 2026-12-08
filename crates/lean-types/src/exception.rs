//! `Lean.Exception` for lean-obj's catch combinators (`lean_obj::except`, spec 021 FR5): the
//! predicates Lean's `Core.tryCatch` and `tryCatchRuntimeEx` decide with (Lean/Exception.lean,
//! Lean/CoreM.lean, Lean/Message.lean).

use crate::init::prelude::{Name, NameView};
use crate::lean::exception::kinds;
use crate::lean::exception::{Exception, ExceptionView};
use crate::lean::message::{MessageData, MessageDataView};
use crate::prelude::*;
use lean_obj::except::ExceptionKind;

/// The string components of `n` from the root, `None` if one is numeric.
fn str_components(n: &Name, out: &mut Vec<String>) -> bool {
    match n.view() {
        NameView::Anonymous => true,
        NameView::Str { pre, str } => {
            let ok = str_components(pre, out);
            out.push(str.as_str().to_string());
            ok
        }
        NameView::Num { .. } => false,
        _ => false,
    }
}

/// Whether `msg.stripNestedTags.kind` is `runtime.<last>`: `kind` looks through
/// `withContext`, `withNamingContext` and `ofOriginatingSyntax` to a `tagged` name (or a trace's
/// class), and `stripNestedTags` drops the tag's leading `nested` components.
fn kind_is_runtime(msg: &MessageData, last: &str) -> bool {
    match msg.view() {
        MessageDataView::WithContext { a1, .. }
        | MessageDataView::WithNamingContext { a1, .. }
        | MessageDataView::OfOriginatingSyntax { a1, .. } => kind_is_runtime(a1, last),
        MessageDataView::Tagged { a0, .. } => {
            let mut cs = vec![];
            if !str_components(a0, &mut cs) {
                return false;
            }
            let rest: Vec<&str> = cs
                .iter()
                .map(String::as_str)
                .skip_while(|c| *c == "nested")
                .collect();
            rest == ["runtime", last]
        }
        // A trace node's kind is its class, never stripped.
        MessageDataView::Trace { data, .. } => {
            let mut cs = vec![];
            str_components(data.cls(), &mut cs) && cs == ["runtime", last]
        }
        _ => false,
    }
}

/// Lean's predicates on exceptions beyond the catch rules.
pub trait ExceptionExt {
    /// `Exception.isMaxHeartbeat`.
    fn is_max_heartbeat(&self) -> bool;
    /// `Exception.isMaxRecDepth`.
    fn is_max_rec_depth(&self) -> bool;
}

impl ExceptionExt for Exception {
    fn is_max_heartbeat(&self) -> bool {
        matches!(self.view(), ExceptionView::Error { msg, .. } if kind_is_runtime(msg, "maxHeartbeats"))
    }

    fn is_max_rec_depth(&self) -> bool {
        matches!(self.view(), ExceptionView::Error { msg, .. } if kind_is_runtime(msg, "maxRecDepth"))
    }
}

impl ExceptionKind for kinds::Exception {
    fn is_interrupt(e: &Exception) -> bool {
        // `.internal id _ => id == interruptExceptionId`: the id is a global registered at
        // initialization, read through glue (frontend's `globals`, coming).
        match Self::internal_id(e) {
            Some(_) => {
                todo!("Exception.isInterrupt: interruptExceptionId through lean_types::globals")
            }
            None => false,
        }
    }

    fn is_runtime(e: &Exception) -> bool {
        e.is_max_heartbeat() || e.is_max_rec_depth()
    }

    fn internal_id(e: &Exception) -> Option<usize> {
        match e.view() {
            ExceptionView::Internal { id, .. } => id.idx().to_small(),
            _ => None,
        }
    }
}
