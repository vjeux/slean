//! Lean/Exception.lean: `Exception.hasSyntheticSorry`.

use lean_types::init::data::format::basic::FormatApi;
use lean_types::init::prelude::SyntaxApi;
use lean_types::lean::exception::{Exception, ExceptionView};

/// `Exception.hasSyntheticSorry ex`: an error whose message has a synthetic `sorry` (an error
/// already reported elsewhere).
pub fn has_synthetic_sorry(ex: Exception) -> bool {
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            slean_data::vocab::message::message_has_synthetic_sorry(msg.clone())
        }
        _ => false,
    }
}

/// `Exception.toMessageData ex`: an internal exception as `internal exception #i`.
pub fn to_message_data(ex: Exception) -> lean_types::lean::message::MessageData {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Error { msg, .. } => msg.clone(),
        ExceptionView::Internal { id, .. } => slean_data::vocab::message::message_of_format(
            lean_types::init::data::format::basic::Format::text(lean_obj::LString::new(&format!(
                "internal exception #{}",
                id.idx()
            ))),
        ),
        _ => unreachable!(),
    }
}
/// `Exception.getRef ex`: no position for an internal exception.
pub fn get_ref(ex: &Exception) -> lean_types::init::prelude::Syntax {
    match ex.view() {
        ExceptionView::Error { r#ref, .. } => r#ref.clone(),
        _ => lean_types::init::prelude::Syntax::missing(),
    }
}
/// `Exception.isInterrupt ex`.
pub fn is_interrupt(ex: &Exception) -> bool {
    use lean_types::lean::internal_exception_id::InternalExceptionIdApi;
    match ex.view() {
        ExceptionView::Internal { id, .. } => {
            id.idx()
                == lean_calls::lean::exception::INTERRUPT_EXCEPTION_ID
                    .get()
                    .idx()
        }
        _ => false,
    }
}
/// `Exception.isMaxRecDepth ex`: an error whose message (without nested tags) has kind
/// `runtime.maxRecDepth`.
pub fn is_max_rec_depth(ex: Exception) -> bool {
    let ex = &ex;
    match ex.view() {
        ExceptionView::Error { msg, .. } => {
            let m = slean_data::vocab::message::strip_nested_tags(msg.clone());
            slean_data::vocab::message::kind(&m)
                == slean_data::data::options::name("runtime.maxRecDepth")
        }
        _ => false,
    }
}
